use std::cmp::min;
use std::collections::{HashMap, HashSet};
use std::mem::replace;

use crate::facts::{FileFacts, Origin, Target};
use crate::index::FileId;
use crate::spaces::{Member, SpaceId, Spaces};

const MOST_ENDS: usize = 1024;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum EndKind {
    Named,
    Module,
    Lost,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct End {
    pub(crate) path: String,
    pub(crate) kind: EndKind,
}

struct Lead {
    member: Member,
    path: String,
    inner: usize,
    is_module: bool,
}

enum Work {
    Path(String),
    Lead(Lead),
}

struct Frame {
    index: usize,
    low: usize,
    work: Vec<Work>,
    followed: HashSet<String>,
    ends: Vec<End>,
}

#[derive(Default)]
struct Search {
    frames: Vec<Frame>,
    open: HashMap<Member, usize>,
    unsettled: Vec<(Member, Vec<End>)>,
}

#[derive(Default)]
pub(crate) struct Settled<'before> {
    before: Option<&'before Settled<'before>>,
    members: HashMap<Member, usize>,
    groups: Vec<Vec<End>>,
}

impl<'before> Settled<'before> {
    pub(crate) fn after(before: &'before Self) -> Self {
        Self {
            before: Some(before),
            ..Self::default()
        }
    }

    fn ends(&self, member: Member) -> Option<&[End]> {
        match self.members.get(&member) {
            Some(group) => self.groups.get(*group).map(Vec::as_slice),
            None => self.before?.ends(member),
        }
    }
}

#[derive(Default)]
pub(crate) struct Names {
    spaces: Spaces,
    denoting: HashMap<String, Vec<Member>>,
}

impl Names {
    pub(crate) fn new(files: &mut [FileFacts], settled: &mut Settled<'_>) -> Self {
        let mut names = Self {
            spaces: Spaces::new(files),
            denoting: HashMap::new(),
        };
        for member in names.spaces.passed_on() {
            let ends = names.search(Lead::to(member), settled);
            for name in written(ends, names.spaces.path(member)) {
                names.denoting.entry(name).or_default().push(member);
            }
        }
        names
    }

    pub(crate) fn is_module(&self, name: &str) -> bool {
        self.spaces.is_module(name)
    }

    pub(crate) fn is_folder(&self, path: &str) -> bool {
        self.spaces.is_folder(path)
    }

    pub(crate) fn is_in_project(&self, path: &str) -> bool {
        self.spaces.split(path).is_some()
    }

    pub(crate) fn star_importers(&self, name: &str) -> Vec<FileId> {
        let members = self.denoting.get(name);
        self.spaces
            .star_importers(members.map_or(&[], Vec::as_slice))
    }

    pub(crate) fn denoted(&self, target: &Target, settled: &mut Settled<'_>) -> Vec<String> {
        let Some(module) = &target.module else {
            return self.resolve(target.path.clone(), settled);
        };
        let path = format!("{module}.{}", target.path);
        if target.origin == Origin::Known {
            return self.resolve(path, settled);
        }
        let space = self.spaces.space(module);
        let lead = space.and_then(|space| {
            let (name, inner) = first(&path, module.len() + 1);
            self.lead(space, name, inner)
        });
        let mut found = match lead {
            Some(lead) => {
                let ends = self.search(
                    Lead {
                        path: path.clone(),
                        ..lead
                    },
                    settled,
                );
                written(ends, path)
            }
            None if target.origin == Origin::StarOrBuiltin => {
                vec![format!("builtins.{}", target.path)]
            }
            None => Vec::new(),
        };
        let is_unknown =
            found.is_empty() || space.is_some_and(|space| self.spaces.has_outside_star(space));
        if is_unknown {
            found.extend(target.attribute_name());
        }
        found
    }

    pub(crate) fn resolve(&self, path: String, settled: &mut Settled<'_>) -> Vec<String> {
        if path.starts_with('.') {
            return vec![path];
        }
        match self.enter(&path) {
            Ok(lead) => {
                let ends = self.search(
                    Lead {
                        path: path.clone(),
                        ..lead
                    },
                    settled,
                );
                written(ends, path)
            }
            Err(_) => vec![path],
        }
    }

    pub(crate) fn ends(&self, name: &str) -> Vec<End> {
        match self.enter(name) {
            Ok(lead) => self.search(
                Lead {
                    path: name.to_owned(),
                    ..lead
                },
                &mut Settled::default(),
            ),
            Err(kind) => vec![End {
                path: name.to_owned(),
                kind,
            }],
        }
    }

    fn lead(&self, space: SpaceId, name: &str, inner: usize) -> Option<Lead> {
        Some(Lead {
            member: self.spaces.held(space, name)?,
            path: String::new(),
            inner,
            is_module: false,
        })
    }

    fn enter(&self, path: &str) -> Result<Lead, EndKind> {
        let Some((space, end)) = self.spaces.split(path) else {
            return Err(if self.is_folder(path) {
                EndKind::Module
            } else {
                EndKind::Named
            });
        };
        let is_module = end == path.len();
        if !is_module {
            let (name, inner) = first(path, end + 1);
            if let Some(lead) = self.lead(space, name, inner) {
                return Ok(lead);
            }
        }
        let module = path.get(..end).unwrap_or_default();
        if let Some((package, last)) = module.rsplit_once('.')
            && let Some(package) = self.spaces.space(package)
            && let Some(lead) = self.lead(package, last, end)
        {
            return Ok(Lead { is_module, ..lead });
        }
        Err(if is_module {
            EndKind::Module
        } else {
            EndKind::Lost
        })
    }

    fn search(&self, first: Lead, settled: &mut Settled<'_>) -> Vec<End> {
        let mut search = Search::default();
        let mut frame = Frame {
            index: 0,
            low: 0,
            work: vec![Work::Lead(first)],
            followed: HashSet::new(),
            ends: Vec::new(),
        };
        loop {
            let Some(work) = frame.work.pop() else {
                match search.frames.pop() {
                    Some(outer) => frame = self.close(frame, outer, (&mut search, settled)),
                    None => break,
                }
                continue;
            };
            if let Some(member) = self.advance(work, &mut frame, (&search.open, settled)) {
                let next = self.frame(member, &mut search);
                search.frames.push(replace(&mut frame, next));
            }
        }
        kept(frame.ends)
    }

    fn close(
        &self,
        frame: Frame,
        mut outer: Frame,
        (search, settled): (&mut Search, &mut Settled<'_>),
    ) -> Frame {
        search.unsettled[frame.index].1 = frame.ends;
        if frame.low == frame.index {
            self.settle(search, frame.index, settled);
        } else {
            outer.low = min(outer.low, frame.low);
        }
        outer
    }

    fn frame(&self, member: Member, search: &mut Search) -> Frame {
        let index = search.unsettled.len();
        search.open.insert(member, index);
        search.unsettled.push((member, Vec::new()));
        let mut frame = Frame {
            index,
            low: index,
            work: Vec::new(),
            followed: HashSet::new(),
            ends: Vec::new(),
        };
        let Some(bound) = self.spaces.bound(member) else {
            let sources = self.spaces.sources(member).into_iter();
            let leads = sources.map(|source| Work::Lead(Lead::to(source)));
            frame.work.extend(leads);
            return frame;
        };
        if bound.is_own {
            frame.end(self.spaces.path(member), EndKind::Named);
        }
        let aliases = bound.aliases.iter();
        let aliases = aliases.filter(|alias| frame.followed.insert((*alias).clone()));
        frame
            .work
            .extend(aliases.map(|alias| Work::Path(alias.clone())));
        frame
    }

    fn advance(
        &self,
        work: Work,
        frame: &mut Frame,
        (open, settled): (&HashMap<Member, usize>, &Settled<'_>),
    ) -> Option<Member> {
        let lead = match work {
            Work::Lead(lead) => lead,
            Work::Path(path) => match self.enter(&path) {
                Ok(lead) => Lead { path, ..lead },
                Err(kind) => {
                    frame.end(path, kind);
                    return None;
                }
            },
        };
        let inner = lead.path.get(lead.inner..).unwrap_or_default();
        if let Some(ends) = settled.ends(lead.member) {
            frame.follow(ends, inner);
            return None;
        }
        let member = lead.member;
        let Some(index) = open.get(&member) else {
            frame.work.push(Work::Lead(lead));
            return Some(member);
        };
        frame.low = min(frame.low, *index);
        if lead.is_module {
            frame.end(lead.path, EndKind::Module);
        }
        None
    }

    fn settle(&self, search: &mut Search, from: usize, settled: &mut Settled<'_>) {
        let mut members = Vec::new();
        let mut ends = Vec::new();
        for (member, found) in search.unsettled.drain(from..) {
            search.open.remove(&member);
            members.push(member);
            ends.extend(found);
        }
        if ends.is_empty() {
            let members = members.iter();
            let paths = members.flat_map(|member| self.spaces.submodules(*member));
            ends.extend(paths.map(|path| End {
                path: path.clone(),
                kind: EndKind::Module,
            }));
        }
        let group = settled.groups.len();
        settled.groups.push(kept(ends));
        let members = members.into_iter();
        settled
            .members
            .extend(members.map(|member| (member, group)));
    }
}

impl Lead {
    fn to(member: Member) -> Self {
        Self {
            member,
            path: String::new(),
            inner: 0,
            is_module: false,
        }
    }
}

impl Frame {
    fn end(&mut self, path: String, kind: EndKind) {
        self.ends.push(End { path, kind });
    }

    fn follow(&mut self, ends: &[End], inner: &str) {
        if inner.is_empty() {
            self.ends.extend(ends.iter().cloned());
            return;
        }
        for end in ends {
            let path = format!("{}{inner}", end.path);
            if end.kind != EndKind::Module {
                self.end(path, end.kind);
            } else if self.followed.insert(path.clone()) {
                self.work.push(Work::Path(path));
            } else {
                self.end(path, EndKind::Lost);
            }
        }
    }
}

fn first(path: &str, start: usize) -> (&str, usize) {
    let rest = path.get(start..).unwrap_or_default();
    let name = rest.split('.').next().unwrap_or_default();
    (name, start + name.len())
}

fn written(ends: Vec<End>, path: String) -> Vec<String> {
    if ends.is_empty() {
        return vec![path];
    }
    let mut found: Vec<String> = ends.into_iter().map(|end| end.path).collect();
    found.dedup();
    found
}

fn kept(mut ends: Vec<End>) -> Vec<End> {
    ends.sort_unstable();
    ends.dedup();
    if ends.iter().any(|end| end.kind != EndKind::Lost) {
        ends.retain(|end| end.kind != EndKind::Lost);
    }
    ends.truncate(MOST_ENDS);
    ends
}
