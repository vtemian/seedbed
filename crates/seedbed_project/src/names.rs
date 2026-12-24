use std::collections::{HashMap, HashSet};

use crate::facts::{Bound, FileFacts, Origin, Target};

#[derive(Default)]
struct Namespace {
    bound: HashMap<String, Bound>,
    stars: Vec<String>,
    exports: Option<(HashSet<String>, bool)>,
}

#[derive(Default)]
pub(crate) struct Names {
    modules: HashMap<String, Namespace>,
    resolved: HashMap<String, Vec<String>>,
}

struct Member<'step> {
    module: &'step str,
    name: &'step str,
    inner: &'step str,
}

struct Trail {
    waiting: Vec<String>,
    entered: HashSet<String>,
    found: Vec<String>,
}

impl Names {
    pub(crate) fn add(&mut self, file: &mut FileFacts) {
        let space = self.modules.entry(file.module.clone()).or_default();
        for (name, bound) in file.bound.drain() {
            let known = space.bound.entry(name).or_default();
            known.is_own |= bound.is_own;
            known.aliases.extend(bound.aliases);
        }
        space.stars.extend(file.stars.iter().cloned());
        if space.exports.is_none() {
            let exports = file.exports.as_ref();
            space.exports = exports.map(|exports| {
                let names = exports.names.iter().cloned().collect();
                (names, exports.complete)
            });
        }
    }

    pub(crate) fn is_module(&self, name: &str) -> bool {
        self.modules.contains_key(name)
    }

    pub(crate) fn is_in_project(&self, path: &str) -> bool {
        self.split(path).is_some()
    }

    pub(crate) fn denoted(&mut self, target: &Target) -> Vec<String> {
        let path = match &target.module {
            Some(module) => format!("{module}.{}", target.path),
            None => target.path.clone(),
        };
        if target.origin == Origin::Known {
            return self.resolve(path);
        }
        let found = self.follow(path);
        if found.is_empty() && target.origin == Origin::StarOrBuiltin {
            return vec![format!("builtins.{}", target.path)];
        }
        found
    }

    pub(crate) fn resolve(&mut self, path: String) -> Vec<String> {
        if path.starts_with('.') {
            return vec![path];
        }
        if let Some(found) = self.resolved.get(&path) {
            return found.clone();
        }
        let mut found = self.follow(path.clone());
        if found.is_empty() {
            found.push(path.clone());
        }
        self.resolved.insert(path, found.clone());
        found
    }

    pub(crate) fn exported(&self, module: &str) -> Vec<String> {
        let mut seen: HashSet<&str> = HashSet::from([module]);
        let mut waiting = vec![module];
        let mut names: HashSet<&str> = HashSet::new();
        while let Some(at) = waiting.pop() {
            let Some(space) = self.modules.get(at) else {
                continue;
            };
            let bound = space.bound.keys().map(String::as_str);
            names.extend(bound.filter(|name| space.exports(name)));
            let stars = space.stars.iter().map(String::as_str);
            waiting.extend(stars.filter(|star| seen.insert(star)));
        }
        let Some(space) = self.modules.get(module) else {
            return Vec::new();
        };
        names.retain(|name| space.exports(name));
        let mut names: Vec<String> = names.into_iter().map(str::to_owned).collect();
        names.sort_unstable();
        names
    }

    fn split<'path>(&self, path: &'path str) -> Option<(&'path str, &'path str)> {
        if self.is_module(path) {
            return Some((path, ""));
        }
        let mut end = path.len();
        while let Some(at) = path.get(..end)?.rfind('.') {
            if self.is_module(path.get(..at)?) {
                return Some((path.get(..at)?, path.get(at + 1..)?));
            }
            end = at;
        }
        None
    }

    fn follow(&self, first: String) -> Vec<String> {
        let mut trail = Trail {
            waiting: vec![first],
            entered: HashSet::new(),
            found: Vec::new(),
        };
        while let Some(path) = trail.waiting.pop() {
            self.take(path, &mut trail);
        }
        trail.found.sort_unstable();
        trail.found.dedup();
        trail.found
    }

    fn take(&self, path: String, trail: &mut Trail) {
        let Some((module, rest)) = self.split(&path) else {
            trail.found.push(path);
            return;
        };
        let name = rest.split('.').next().unwrap_or_default();
        let member = Member {
            module,
            name,
            inner: rest.get(name.len()..).unwrap_or_default(),
        };
        if !name.is_empty() && self.enter(&member, &path, trail) {
            return;
        }
        if let Some((package, last)) = module.rsplit_once('.') {
            let submodule = Member {
                module: package,
                name: last,
                inner: path.get(module.len()..).unwrap_or_default(),
            };
            if self.enter(&submodule, &path, trail) {
                return;
            }
        }
        if rest.is_empty() {
            trail.found.push(path);
        }
    }

    fn enter(&self, member: &Member<'_>, path: &str, trail: &mut Trail) -> bool {
        let Member {
            module,
            name,
            inner,
        } = *member;
        let Some(space) = self.modules.get(module) else {
            return false;
        };
        if !trail.entered.insert(format!("{module}.{name}")) {
            return false;
        }
        let Some(bound) = space.bound.get(name) else {
            let providers = self.star_providers(space, name);
            let open = providers.iter().map(|star| format!("{star}.{name}{inner}"));
            trail.waiting.extend(open);
            return !providers.is_empty();
        };
        if bound.is_own {
            trail.found.push(path.to_owned());
        }
        for alias in &bound.aliases {
            let next = format!("{alias}{inner}");
            if next == path {
                trail.found.push(next);
            } else {
                trail.waiting.push(next);
            }
        }
        true
    }

    fn star_providers<'names>(
        &'names self,
        space: &'names Namespace,
        name: &str,
    ) -> Vec<&'names str> {
        let mut seen: HashSet<&str> = HashSet::new();
        let mut found = Vec::new();
        let mut waiting = vec![space];
        while let Some(space) = waiting.pop() {
            let stars = space.stars.iter().filter_map(|star| {
                let from = self.modules.get(star).filter(|from| from.exports(name))?;
                seen.insert(star).then_some((star.as_str(), from))
            });
            let (binding, passing): (Vec<_>, Vec<_>) =
                stars.partition(|(_, from)| from.bound.contains_key(name));
            found.extend(binding.into_iter().map(|(star, _)| star));
            waiting.extend(passing.into_iter().map(|(_, from)| from));
        }
        found
    }
}

impl Namespace {
    fn exports(&self, name: &str) -> bool {
        let is_public = !name.starts_with('_');
        match &self.exports {
            Some((names, complete)) => names.contains(name) || (is_public && !complete),
            None => is_public,
        }
    }
}
