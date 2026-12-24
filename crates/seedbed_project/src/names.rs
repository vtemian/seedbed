use std::cmp::min;
use std::collections::{HashMap, HashSet};
use std::mem::{replace, take};

use crate::facts::{Bound, FileFacts, Origin, Target};
use crate::index::FileId;

const MOST_ENDS: usize = 1024;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct SpaceId(usize);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct NameId(usize);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Member {
    space: SpaceId,
    name: NameId,
}

#[derive(Default)]
struct Namespace {
    module: String,
    bound: HashMap<NameId, Bound>,
    stars: Vec<SpaceId>,
    exports: Option<(HashSet<NameId>, bool)>,
    starred: Option<HashSet<NameId>>,
    importers: Vec<SpaceId>,
    star_files: Vec<FileId>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum EndKind {
    Named,
    Module,
    Lost,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct End {
    path: String,
    kind: EndKind,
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
pub(crate) struct Names {
    spaces: Vec<Namespace>,
    modules: HashMap<String, SpaceId>,
    folders: HashSet<String>,
    texts: Vec<String>,
    ids: HashMap<String, NameId>,
    settled: HashMap<Member, usize>,
    groups: Vec<Vec<End>>,
}

#[derive(Default)]
pub(crate) struct Stars {
    spaces: Vec<StarSpace>,
    denoting: HashMap<String, Vec<Member>>,
}

struct StarSpace {
    bound: HashSet<NameId>,
    starred: HashSet<NameId>,
    importers: Vec<SpaceId>,
    files: Vec<FileId>,
}

impl Names {
    pub(crate) fn new(files: &mut [FileFacts]) -> Self {
        let mut names = Self::default();
        for file in files.iter() {
            names.module(&file.module);
        }
        for (at, file) in files.iter_mut().enumerate() {
            names.add(FileId(at), file);
        }
        names.star();
        names
    }

    pub(crate) fn is_module(&self, name: &str) -> bool {
        self.modules.contains_key(name)
    }

    pub(crate) fn is_folder(&self, path: &str) -> bool {
        self.folders.contains(path)
    }

    pub(crate) fn is_in_project(&self, path: &str) -> bool {
        self.split(path).is_some()
    }

    pub(crate) fn denoted(&mut self, target: &Target) -> Vec<String> {
        let Some(module) = &target.module else {
            return self.resolve(target.path.clone());
        };
        let path = format!("{module}.{}", target.path);
        if target.origin == Origin::Known {
            return self.resolve(path);
        }
        let lead = self.modules.get(module).and_then(|space| {
            let (name, inner) = first(&path, module.len() + 1);
            self.lead(*space, name, inner)
        });
        match lead {
            Some(lead) => self.follow(path, lead),
            None if target.origin == Origin::StarOrBuiltin => {
                vec![format!("builtins.{}", target.path)]
            }
            None => Vec::new(),
        }
    }

    pub(crate) fn resolve(&mut self, path: String) -> Vec<String> {
        if path.starts_with('.') {
            return vec![path];
        }
        match self.enter(&path) {
            Ok(lead) => self.follow(path, lead),
            Err(_) => vec![path],
        }
    }

    pub(crate) fn into_stars(mut self) -> Stars {
        let mut denoting: HashMap<String, Vec<Member>> = HashMap::new();
        for member in self.given() {
            let names = self.search(Lead::to(member), self.path(member));
            for name in names {
                denoting.entry(name).or_default().push(member);
            }
        }
        let spaces = self.spaces.into_iter().map(|space| StarSpace {
            bound: space.bound.into_keys().collect(),
            starred: space.starred.unwrap_or_default(),
            importers: space.importers,
            files: space.star_files,
        });
        Stars {
            spaces: spaces.collect(),
            denoting,
        }
    }

    fn follow(&mut self, path: String, mut lead: Lead) -> Vec<String> {
        lead.path.clone_from(&path);
        self.search(lead, path)
    }

    fn given(&self) -> Vec<Member> {
        let spaces = (0..).map(SpaceId).zip(&self.spaces);
        let bound = spaces.flat_map(|(space, held)| {
            let names = held.bound.keys();
            names.map(move |name| Member { space, name: *name })
        });
        bound
            .filter(|member| self.gives(member.space, member.name))
            .collect()
    }

    fn module(&mut self, name: &str) {
        if self.is_module(name) {
            return;
        }
        self.modules
            .insert(name.to_owned(), SpaceId(self.spaces.len()));
        self.spaces.push(Namespace {
            module: name.to_owned(),
            ..Namespace::default()
        });
        let mut inner = name;
        while let Some((folder, _)) = inner.rsplit_once('.')
            && self.folders.insert(folder.to_owned())
        {
            inner = folder;
        }
    }

    fn intern(&mut self, name: &str) -> NameId {
        if let Some(id) = self.ids.get(name) {
            return *id;
        }
        let id = NameId(self.texts.len());
        self.ids.insert(name.to_owned(), id);
        self.texts.push(name.to_owned());
        id
    }

    fn add(&mut self, id: FileId, file: &mut FileFacts) {
        let Some(at) = self.modules.get(&file.module).copied() else {
            return;
        };
        for star in &file.stars {
            if let Some(star) = self.modules.get(star) {
                self.spaces[at.0].stars.push(*star);
                self.spaces[star.0].star_files.push(id);
            }
        }
        for (name, bound) in file.bound.drain() {
            let name = self.intern(&name);
            let known = self.spaces[at.0].bound.entry(name).or_default();
            known.is_own |= bound.is_own;
            known.aliases.extend(bound.aliases);
        }
        if self.spaces[at.0].exports.is_none()
            && let Some(exports) = &file.exports
        {
            let names = exports.names.iter().map(|name| self.intern(name));
            self.spaces[at.0].exports = Some((names.collect(), exports.complete));
        }
    }

    fn star(&mut self) {
        for at in 0..self.spaces.len() {
            let mut stars = take(&mut self.spaces[at].stars);
            stars.sort_unstable();
            stars.dedup();
            for star in &stars {
                self.spaces[star.0].importers.push(SpaceId(at));
            }
            self.spaces[at].stars = stars;
        }
        let mut waiting = Vec::new();
        for at in 0..self.spaces.len() {
            if self.spaces[at].importers.is_empty() {
                continue;
            }
            let space = SpaceId(at);
            let bound = self.spaces[at].bound.keys().copied();
            let exported = bound.filter(|name| self.exports(space, *name));
            let exported: HashSet<NameId> = exported.collect();
            waiting.extend(exported.iter().map(|name| Member { space, name: *name }));
            self.spaces[at].starred = Some(exported);
        }
        while let Some(Member { space, name }) = waiting.pop() {
            let importers = self.spaces[space.0].importers.iter().copied();
            let passing = importers.filter(|importer| self.exports(*importer, name));
            let mut passing: Vec<SpaceId> = passing.collect();
            passing.retain(|space| {
                let starred = self.spaces[space.0].starred.as_mut();
                starred.is_some_and(|starred| starred.insert(name))
            });
            waiting.extend(passing.into_iter().map(|space| Member { space, name }));
        }
    }

    fn exports(&self, space: SpaceId, name: NameId) -> bool {
        let is_public = !self.texts[name.0].starts_with('_');
        match &self.spaces[space.0].exports {
            Some((names, complete)) => names.contains(&name) || (is_public && !complete),
            None => is_public,
        }
    }

    fn gives(&self, space: SpaceId, name: NameId) -> bool {
        let starred = self.spaces[space.0].starred.as_ref();
        starred.is_some_and(|starred| starred.contains(&name))
    }

    fn holds(&self, space: SpaceId, name: NameId) -> bool {
        let held = &self.spaces[space.0];
        held.bound.contains_key(&name) || held.stars.iter().any(|star| self.gives(*star, name))
    }

    fn split(&self, path: &str) -> Option<(SpaceId, usize)> {
        let mut end = path.len();
        loop {
            if let Some(space) = self.modules.get(path.get(..end)?) {
                return Some((*space, end));
            }
            end = path.get(..end)?.rfind('.')?;
        }
    }

    fn lead(&self, space: SpaceId, name: &str, inner: usize) -> Option<Lead> {
        let name = *self.ids.get(name)?;
        self.holds(space, name).then_some(Lead {
            member: Member { space, name },
            path: String::new(),
            inner,
            is_module: false,
        })
    }

    fn enter(&self, path: &str) -> Result<Lead, EndKind> {
        let Some((space, end)) = self.split(path) else {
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
            && let Some(package) = self.modules.get(package)
            && let Some(lead) = self.lead(*package, last, end)
        {
            return Ok(Lead { is_module, ..lead });
        }
        Err(if is_module {
            EndKind::Module
        } else {
            EndKind::Lost
        })
    }

    fn search(&mut self, first: Lead, written: String) -> Vec<String> {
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
                    Some(outer) => frame = self.close(frame, outer, &mut search),
                    None => break,
                }
                continue;
            };
            if let Some(member) = self.advance(work, &mut frame, &search.open) {
                let next = self.frame(member, &mut search);
                search.frames.push(replace(&mut frame, next));
            }
        }
        if frame.ends.is_empty() {
            return vec![written];
        }
        let ends = kept(frame.ends).into_iter();
        let mut found: Vec<String> = ends.map(|end| end.path).collect();
        found.dedup();
        found
    }

    fn close(&mut self, frame: Frame, mut outer: Frame, search: &mut Search) -> Frame {
        search.unsettled[frame.index].1 = frame.ends;
        if frame.low == frame.index {
            self.settle(search, frame.index);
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
        let space = &self.spaces[member.space.0];
        if let Some(bound) = space.bound.get(&member.name) {
            if bound.is_own {
                frame.end(self.path(member), EndKind::Named);
            }
            let aliases = bound.aliases.iter();
            let aliases = aliases.filter(|alias| frame.followed.insert((*alias).clone()));
            frame
                .work
                .extend(aliases.map(|alias| Work::Path(alias.clone())));
            return frame;
        }
        let stars = space.stars.iter();
        let stars = stars.filter(|star| self.gives(**star, member.name));
        frame.work.extend(stars.map(|star| {
            Work::Lead(Lead::to(Member {
                space: *star,
                name: member.name,
            }))
        }));
        frame
    }

    fn advance(
        &self,
        work: Work,
        frame: &mut Frame,
        open: &HashMap<Member, usize>,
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
        if let Some(group) = self.settled.get(&lead.member) {
            frame.follow(&self.groups[*group], inner);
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

    fn settle(&mut self, search: &mut Search, from: usize) {
        let mut members = Vec::new();
        let mut ends = Vec::new();
        for (member, found) in search.unsettled.drain(from..) {
            search.open.remove(&member);
            members.push(member);
            ends.extend(found);
        }
        let group = self.groups.len();
        self.groups.push(kept(ends));
        let members = members.into_iter();
        self.settled.extend(members.map(|member| (member, group)));
    }

    fn path(&self, member: Member) -> String {
        let module = &self.spaces[member.space.0].module;
        format!("{module}.{}", self.texts[member.name.0])
    }
}

impl Stars {
    pub(crate) fn importers_of(&self, name: &str) -> Vec<FileId> {
        let mut found = Vec::new();
        let mut seen = HashSet::new();
        let denoting = self.denoting.get(name).into_iter().flatten();
        let mut waiting: Vec<Member> = denoting.copied().collect();
        while let Some(member) = waiting.pop() {
            if !seen.insert(member) {
                continue;
            }
            let Member { space, name } = member;
            let space = &self.spaces[space.0];
            found.extend(&space.files);
            let passing = space.importers.iter().filter(|importer| {
                let importer = &self.spaces[importer.0];
                importer.starred.contains(&name) && !importer.bound.contains(&name)
            });
            waiting.extend(passing.map(|importer| Member {
                space: *importer,
                name,
            }));
        }
        found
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

fn kept(mut ends: Vec<End>) -> Vec<End> {
    ends.sort_unstable();
    ends.dedup();
    if ends.iter().any(|end| end.kind != EndKind::Lost) {
        ends.retain(|end| end.kind != EndKind::Lost);
    }
    ends.truncate(MOST_ENDS);
    ends
}
