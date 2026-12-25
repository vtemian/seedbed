const HERE: &str = ".";

#[derive(Clone, Debug, PartialEq, Eq)]
enum Segment {
    Literal(String),
    Glob(Vec<char>),
    Any,
}

impl Segment {
    fn read(text: &str, in_a_pattern: bool) -> Option<Self> {
        if !in_a_pattern || !text.contains(['*', '?']) {
            return Some(Self::Literal(text.to_owned()));
        }
        if text == "**" {
            return Some(Self::Any);
        }
        (!text.contains("**")).then(|| Self::Glob(text.chars().collect()))
    }

    fn takes(&self, name: &str, hidden: Hidden) -> bool {
        let skipped = hidden == Hidden::NamedOnly && is_hidden(name);
        match self {
            Self::Literal(literal) => literal == name,
            Self::Glob(glob) => !skipped && matches_glob(glob, name),
            Self::Any => false,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Hidden {
    Matched,
    NamedOnly,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PathPattern {
    text: String,
    segments: Vec<Segment>,
}

impl PartialEq<&str> for PathPattern {
    fn eq(&self, other: &&str) -> bool {
        self.text == *other
    }
}

impl PathPattern {
    #[must_use]
    pub fn new(entry: &str) -> Option<Self> {
        let text = normalised(entry)?;
        let in_a_pattern = text.contains(['*', '?']);
        if in_a_pattern && text.contains(['[', '\\']) {
            return None;
        }
        let segments = names(&text)
            .map(|name| Segment::read(name, in_a_pattern))
            .collect::<Option<Vec<Segment>>>()?;
        Some(Self { text, segments })
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.text
    }

    #[must_use]
    pub fn is_pattern(&self) -> bool {
        self.segments
            .iter()
            .any(|segment| !matches!(segment, Segment::Literal(_)))
    }

    #[must_use]
    pub fn covers(&self, path: &str) -> bool {
        self.matched_depths(path).next().is_some()
    }

    #[must_use]
    pub fn may_cover_below(&self, folder: &str) -> bool {
        let mut states = start(&self.segments);
        for name in names(folder) {
            if is_matched(&states) {
                return true;
            }
            states = step(&self.segments, &states, name, Hidden::Matched);
        }
        states.contains(&true)
    }

    pub(crate) fn walks(&self, path: &str, is_folder: bool) -> bool {
        let mut states = start(&self.segments);
        let mut covered = is_matched(&states);
        for name in names(path) {
            states = step(&self.segments, &states, name, Hidden::NamedOnly);
            covered = is_matched(&states) || (covered && !is_hidden(name));
        }
        let leads_on = states.iter().take(self.segments.len()).any(|state| *state);
        covered || (is_folder && leads_on)
    }

    pub(crate) fn matched_depths<'run>(
        &'run self,
        path: &'run str,
    ) -> impl Iterator<Item = usize> + 'run {
        depths(&self.segments, path)
    }

    #[must_use]
    pub fn deepest_named_depth(&self, path: &str) -> Option<usize> {
        depths(self.named(), path).last()
    }

    fn named(&self) -> &[Segment] {
        let kept = self
            .segments
            .iter()
            .rposition(|segment| *segment != Segment::Any)
            .map_or(0, |last| last + 1);
        &self.segments[..kept]
    }

    pub(crate) fn without_trailing_double_stars(&self) -> Self {
        let mut shorter = self.clone();
        shorter.segments.truncate(self.named().len());
        let kept: Vec<&str> = names(&self.text).take(shorter.segments.len()).collect();
        shorter.text = if kept.is_empty() {
            HERE.to_owned()
        } else {
            kept.join("/")
        };
        shorter
    }
}

fn depths<'run>(segments: &'run [Segment], path: &'run str) -> impl Iterator<Item = usize> + 'run {
    let mut states = start(segments);
    let first = is_matched(&states).then_some(0);
    let later = names(path).enumerate().filter_map(move |(at, name)| {
        states = step(segments, &states, name, Hidden::Matched);
        is_matched(&states).then_some(at + 1)
    });
    first.into_iter().chain(later)
}

fn start(segments: &[Segment]) -> Vec<bool> {
    let mut states = vec![false; segments.len() + 1];
    states[0] = true;
    skip_double_stars(segments, &mut states);
    states
}

fn step(segments: &[Segment], states: &[bool], name: &str, hidden: Hidden) -> Vec<bool> {
    let mut next = vec![false; states.len()];
    let any_takes = !(hidden == Hidden::NamedOnly && is_hidden(name));
    for (at, segment) in segments.iter().enumerate() {
        if !states[at] {
            continue;
        }
        if *segment == Segment::Any {
            next[at] |= any_takes;
        } else if segment.takes(name, hidden) {
            next[at + 1] = true;
        }
    }
    skip_double_stars(segments, &mut next);
    next
}

fn skip_double_stars(segments: &[Segment], states: &mut [bool]) {
    for (at, segment) in segments.iter().enumerate() {
        if states[at] && *segment == Segment::Any {
            states[at + 1] = true;
        }
    }
}

fn is_matched(states: &[bool]) -> bool {
    states.last() == Some(&true)
}

fn normalised(entry: &str) -> Option<String> {
    if entry.is_empty() || entry.starts_with('/') {
        return None;
    }
    let parts: Vec<&str> = names(entry).collect();
    if parts.contains(&"..") {
        return None;
    }
    if parts.is_empty() {
        return Some(HERE.to_owned());
    }
    Some(parts.join("/"))
}

fn names(path: &str) -> impl Iterator<Item = &str> {
    path.split('/')
        .filter(|name| !name.is_empty() && *name != HERE)
}

fn is_hidden(name: &str) -> bool {
    name.starts_with('.')
}

fn matches_glob(glob: &[char], name: &str) -> bool {
    let name: Vec<char> = name.chars().collect();
    let (mut at, mut read) = (0, 0);
    let mut star = None;
    while let Some(&character) = name.get(read) {
        match glob.get(at) {
            Some('*') => {
                star = Some((at, read));
                at += 1;
            }
            Some(&wanted) if wanted == '?' || wanted == character => {
                at += 1;
                read += 1;
            }
            Some(_) | None => {
                let Some((back, taken)) = star else {
                    return false;
                };
                star = Some((back, taken + 1));
                at = back + 1;
                read = taken + 1;
            }
        }
    }
    glob.iter().skip(at).all(|rest| *rest == '*')
}
