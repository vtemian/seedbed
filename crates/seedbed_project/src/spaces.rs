use std::collections::{HashMap, HashSet};
use std::mem::{replace, take};

use crate::facts::{Bound, FileFacts};
use crate::index::FileId;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct SpaceId(usize);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct NameId(usize);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Member {
    pub(crate) space: SpaceId,
    pub(crate) name: NameId,
}

type Submodules = HashMap<NameId, Vec<String>>;

#[derive(Default)]
struct Namespace {
    module: String,
    bound: HashMap<NameId, Bound>,
    submodules: Submodules,
    exports: Option<(HashSet<NameId>, bool)>,
    stars: Vec<SpaceId>,
    importers: Vec<SpaceId>,
    files: Vec<FileId>,
    starred: HashSet<NameId>,
    has_outside_star: bool,
    circle: Option<SpaceId>,
}

#[derive(Default)]
struct Circle {
    readers: Vec<(FileId, Vec<SpaceId>)>,
    binders: HashMap<NameId, Vec<SpaceId>>,
    stars: Vec<(SpaceId, SpaceId)>,
    importers: Vec<(SpaceId, SpaceId)>,
}

#[derive(Default)]
pub(crate) struct Spaces {
    namespaces: Vec<Namespace>,
    circles: HashMap<SpaceId, Circle>,
    modules: HashMap<String, SpaceId>,
    folders: HashSet<String>,
    texts: Vec<String>,
    ids: HashMap<String, NameId>,
}

impl Spaces {
    pub(crate) fn new(files: &mut [FileFacts]) -> Self {
        let mut spaces = Self::default();
        for file in files.iter() {
            spaces.module(&file.module);
        }
        for (at, file) in files.iter_mut().enumerate() {
            spaces.add(FileId(at), file);
        }
        spaces.link();
        spaces.spread_outside_stars();
        spaces.join_circles();
        spaces.pass_names_on();
        spaces
    }

    pub(crate) fn space(&self, module: &str) -> Option<SpaceId> {
        self.modules.get(module).copied()
    }

    pub(crate) fn is_module(&self, name: &str) -> bool {
        self.modules.contains_key(name)
    }

    pub(crate) fn is_folder(&self, path: &str) -> bool {
        self.folders.contains(path)
    }

    pub(crate) fn split(&self, path: &str) -> Option<(SpaceId, usize)> {
        let mut end = path.len();
        loop {
            if let Some(space) = self.modules.get(path.get(..end)?) {
                return Some((*space, end));
            }
            end = path.get(..end)?.rfind('.')?;
        }
    }

    pub(crate) fn path(&self, member: Member) -> String {
        let module = &self.namespaces[member.space.0].module;
        format!("{module}.{}", self.texts[member.name.0])
    }

    pub(crate) fn has_outside_star(&self, space: SpaceId) -> bool {
        self.namespaces[space.0].has_outside_star
    }

    pub(crate) fn bound(&self, member: Member) -> Option<&Bound> {
        self.namespaces[member.space.0].bound.get(&member.name)
    }

    pub(crate) fn submodules(&self, member: Member) -> &[String] {
        let submodules = &self.namespaces[member.space.0].submodules;
        submodules.get(&member.name).map_or(&[], Vec::as_slice)
    }

    pub(crate) fn held(&self, space: SpaceId, name: &str) -> Option<Member> {
        let name = *self.ids.get(name)?;
        let member = Member { space, name };
        let stars = &self.namespaces[space.0].stars;
        let is_held = self.bound(member).is_some()
            || self.seat(member) != member && self.gives(member)
            || stars
                .iter()
                .any(|star| self.gives(Member { space: *star, name }));
        is_held.then_some(member)
    }

    pub(crate) fn sources(&self, member: Member) -> Vec<Member> {
        let name = member.name;
        if let Some(circle) = self.circles.get(&member.space) {
            let binders = circle.binders.get(&name).into_iter().flatten();
            let binders = binders.map(|space| Member {
                space: *space,
                name,
            });
            let stars = circle.stars.iter();
            let stars = stars.filter(|(space, _)| self.is_free(*space, name));
            return binders
                .chain(self.giving(stars.map(|(_, star)| star), name))
                .collect();
        }
        let seat = self.seat(member);
        if seat != member {
            return vec![seat];
        }
        self.giving(self.namespaces[member.space.0].stars.iter(), name)
    }

    pub(crate) fn passed_on(&self) -> Vec<Member> {
        let mut found = Vec::new();
        for (space, held) in (0..).map(SpaceId).zip(&self.namespaces) {
            if self.circles.contains_key(&space) {
                continue;
            }
            let names = held.bound.keys().chain(held.submodules.keys());
            let members = names.map(|name| Member { space, name: *name });
            found.extend(members.filter(|member| self.gives(*member)));
        }
        found
    }

    pub(crate) fn star_importers(&self, members: &[Member]) -> Vec<FileId> {
        let mut found = Vec::new();
        let mut seen = HashSet::new();
        let mut waiting = members.to_vec();
        while let Some(member) = waiting.pop() {
            if !seen.insert(member) {
                continue;
            }
            let name = member.name;
            let mut importers = if let Some(circle) = self.circles.get(&member.space) {
                found.extend(self.readers_around(circle, name));
                let importers = circle.importers.iter();
                let importers = importers.filter(|(space, _)| self.is_free(*space, name));
                importers.map(|(_, importer)| *importer).collect()
            } else {
                found.extend(&self.namespaces[member.space.0].files);
                waiting.extend(Some(self.seat(member)).filter(|seat| *seat != member));
                self.importers_outside(member)
            };
            importers.retain(|space| self.is_free(*space, name));
            waiting.extend(self.giving(importers.iter(), name));
        }
        found
    }

    fn readers_around(&self, circle: &Circle, name: NameId) -> Vec<FileId> {
        let readers = circle.readers.iter();
        let readers =
            readers.filter(|(_, members)| members.iter().any(|space| self.is_free(*space, name)));
        readers.map(|(file, _)| *file).collect()
    }

    fn importers_outside(&self, member: Member) -> Vec<SpaceId> {
        let importers = &self.namespaces[member.space.0].importers;
        let seat = self.seat(member);
        if seat == member {
            return importers.clone();
        }
        let is_outside =
            |importer: &&SpaceId| self.namespaces[importer.0].circle != Some(seat.space);
        importers.iter().filter(is_outside).copied().collect()
    }

    fn giving<'space, I>(&self, spaces: I, name: NameId) -> Vec<Member>
    where
        I: Iterator<Item = &'space SpaceId>,
    {
        let members = spaces.map(|space| Member {
            space: *space,
            name,
        });
        let giving = members.filter(|member| self.gives(*member));
        let mut found: Vec<Member> = giving
            .map(|member| {
                if self.is_free(member.space, name) {
                    self.seat(member)
                } else {
                    member
                }
            })
            .collect();
        found.sort_unstable();
        found.dedup();
        found
    }

    fn is_free(&self, space: SpaceId, name: NameId) -> bool {
        !self.namespaces[space.0].bound.contains_key(&name)
    }

    fn is_public(&self, name: NameId) -> bool {
        !self.texts[name.0].starts_with('_')
    }

    fn seat(&self, member: Member) -> Member {
        match self.namespaces[member.space.0].circle {
            Some(space) if self.is_public(member.name) => Member { space, ..member },
            Some(_) | None => member,
        }
    }

    fn gives(&self, member: Member) -> bool {
        let seat = self.seat(member);
        self.namespaces[seat.space.0].starred.contains(&seat.name)
    }

    fn passes_all(&self, space: SpaceId) -> bool {
        let exports = self.namespaces[space.0].exports.as_ref();
        exports.is_none_or(|(_, complete)| !complete)
    }

    fn exports(&self, member: Member) -> bool {
        let exports = self.namespaces[member.space.0].exports.as_ref();
        exports.is_some_and(|(names, _)| names.contains(&member.name))
            || (self.is_public(member.name) && self.passes_all(member.space))
    }

    fn module(&mut self, name: &str) {
        if self.is_module(name) {
            return;
        }
        self.modules
            .insert(name.to_owned(), SpaceId(self.namespaces.len()));
        self.namespaces.push(Namespace {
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
        let Some(at) = self.space(&file.module) else {
            return;
        };
        for star in &file.stars {
            if let Some(star) = self.space(star) {
                self.namespaces[at.0].stars.push(star);
                self.namespaces[star.0].files.push(id);
            } else {
                self.namespaces[at.0].has_outside_star = true;
            }
        }
        for (name, bound) in file.bound.drain() {
            let name = self.intern(&name);
            let known = self.namespaces[at.0].bound.entry(name).or_default();
            known.is_own |= bound.is_own;
            known.aliases.extend(bound.aliases);
        }
        if self.namespaces[at.0].exports.is_none()
            && let Some(exports) = &file.exports
        {
            let names = exports.names.iter().map(|name| self.intern(name));
            self.namespaces[at.0].exports = Some((names.collect(), exports.complete));
        }
    }

    fn link(&mut self) {
        for at in 0..self.namespaces.len() {
            let mut stars = take(&mut self.namespaces[at].stars);
            stars.sort_unstable();
            stars.dedup();
            for star in &stars {
                self.namespaces[star.0].importers.push(SpaceId(at));
            }
            self.namespaces[at].stars = stars;
            self.namespaces[at].submodules = self.submodules_in_all(SpaceId(at));
        }
    }

    fn submodules_in_all(&self, space: SpaceId) -> Submodules {
        let exports = self.namespaces[space.0].exports.iter();
        let names = exports.flat_map(|(names, _)| names);
        let free = names.filter(|name| self.is_free(space, **name));
        let paths = free.map(|name| (*name, self.path(Member { space, name: *name })));
        let modules = paths.filter(|(_, path)| self.is_module(path) || self.is_folder(path));
        modules.map(|(name, path)| (name, vec![path])).collect()
    }

    fn spread_outside_stars(&mut self) {
        let spaces = (0..self.namespaces.len()).map(SpaceId);
        let mut waiting: Vec<SpaceId> = spaces
            .filter(|space| self.has_outside_star(*space))
            .collect();
        while let Some(space) = waiting.pop() {
            if !self.passes_all(space) {
                continue;
            }
            let mut importers = self.namespaces[space.0].importers.clone();
            importers.retain(|importer| {
                !replace(&mut self.namespaces[importer.0].has_outside_star, true)
            });
            waiting.append(&mut importers);
        }
    }

    fn join_circles(&mut self) {
        for members in self.rings() {
            let id = SpaceId(self.namespaces.len());
            for space in &members {
                self.namespaces[space.0].circle = Some(id);
            }
            let (circle, submodules) = self.circle(id, &members);
            self.circles.insert(id, circle);
            self.namespaces.push(Namespace {
                submodules,
                ..Namespace::default()
            });
        }
    }

    fn circle(&self, id: SpaceId, members: &[SpaceId]) -> (Circle, Submodules) {
        let mut circle = Circle::default();
        let mut submodules = Submodules::new();
        let mut readers: HashMap<FileId, Vec<SpaceId>> = HashMap::new();
        for space in members {
            let held = &self.namespaces[space.0];
            for name in held.bound.keys() {
                circle.binders.entry(*name).or_default().push(*space);
            }
            for file in &held.files {
                readers.entry(*file).or_default().push(*space);
            }
            for (name, paths) in &held.submodules {
                let known = submodules.entry(*name).or_default();
                known.extend(paths.iter().cloned());
            }
            let is_outer = |other: &&SpaceId| self.namespaces[other.0].circle != Some(id);
            let stars = held.stars.iter().filter(is_outer);
            circle.stars.extend(stars.map(|star| (*space, *star)));
            let importers = held.importers.iter().filter(is_outer);
            let importers = importers.map(|importer| (*space, *importer));
            circle.importers.extend(importers);
        }
        circle.readers = readers.into_iter().collect();
        (circle, submodules)
    }

    fn rings(&self) -> Vec<Vec<SpaceId>> {
        let mut finished = self.in_order_of_finish();
        let mut left: HashSet<SpaceId> = finished.iter().copied().collect();
        let mut rings = Vec::new();
        while let Some(start) = finished.pop() {
            if !left.remove(&start) {
                continue;
            }
            let mut ring = vec![start];
            let mut read = 0;
            while let Some(space) = ring.get(read) {
                let importers = self.namespaces[space.0].importers.iter();
                ring.extend(importers.filter(|importer| left.remove(*importer)));
                read += 1;
            }
            if ring.len() > 1 {
                ring.sort_unstable();
                rings.push(ring);
            }
        }
        rings
    }

    fn in_order_of_finish(&self) -> Vec<SpaceId> {
        let mut seen = HashSet::new();
        let mut finished = Vec::new();
        let mut path = Vec::new();
        for start in (0..self.namespaces.len()).map(SpaceId) {
            if self.passes_all(start) && seen.insert(start) {
                path.push((start, 0));
            }
            self.finish(&mut path, &mut seen, &mut finished);
        }
        finished
    }

    fn finish(
        &self,
        path: &mut Vec<(SpaceId, usize)>,
        seen: &mut HashSet<SpaceId>,
        finished: &mut Vec<SpaceId>,
    ) {
        while let Some((space, next)) = path.pop() {
            let Some(star) = self.namespaces[space.0].stars.get(next) else {
                finished.push(space);
                continue;
            };
            path.push((space, next + 1));
            let is_new = self.passes_all(*star) && seen.insert(*star);
            path.extend(is_new.then_some((*star, 0)));
        }
    }

    fn pass_names_on(&mut self) {
        let mut waiting = Vec::new();
        for (space, held) in (0..).map(SpaceId).zip(&self.namespaces) {
            let names = held.bound.keys().chain(held.submodules.keys());
            let members = names.map(|name| Member { space, name: *name });
            waiting.extend(members.filter_map(|member| self.passing(member)));
        }
        waiting.retain(|member| self.namespaces[member.space.0].starred.insert(member.name));
        while let Some(Member { space, name }) = waiting.pop() {
            let importers: Vec<SpaceId> = match self.circles.get(&space) {
                Some(circle) => circle.importers.iter().map(|(_, space)| *space).collect(),
                None => self.namespaces[space.0].importers.clone(),
            };
            let members = importers.into_iter().map(|space| Member { space, name });
            let mut passing: Vec<Member> =
                members.filter_map(|member| self.passing(member)).collect();
            passing.retain(|seat| self.namespaces[seat.space.0].starred.insert(name));
            waiting.append(&mut passing);
        }
    }

    fn passing(&self, member: Member) -> Option<Member> {
        let is_imported = !self.namespaces[member.space.0].importers.is_empty();
        (is_imported && self.exports(member)).then(|| self.seat(member))
    }
}
