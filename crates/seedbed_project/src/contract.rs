#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayerModule {
    pub name: String,
    pub optional: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layer {
    pub modules: Vec<LayerModule>,
    pub independent: bool,
}

impl Layer {
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        let independent = !text.contains(':');
        if !independent && text.contains('|') {
            return None;
        }
        let separator = if independent { '|' } else { ':' };
        let modules = text
            .split(separator)
            .map(|part| layer_module(part.trim()))
            .collect::<Option<_>>()?;
        Some(Self {
            modules,
            independent,
        })
    }
}

fn layer_module(part: &str) -> Option<LayerModule> {
    let inner = part
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'));
    let name = inner.unwrap_or(part);
    let is_plain = name
        .split('.')
        .all(|segment| !segment.is_empty() && !segment.contains(['*', '(', ')', ' ']));
    is_plain.then(|| LayerModule {
        name: name.to_owned(),
        optional: inner.is_some(),
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Segment<'text> {
    One,
    Many,
    Named(&'text str),
}

fn segment(text: &str) -> Option<Segment<'_>> {
    match text {
        "*" => Some(Segment::One),
        "**" => Some(Segment::Many),
        name => (!name.is_empty() && !name.contains(['*', ' '])).then_some(Segment::Named(name)),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleExpression(String);

impl ModuleExpression {
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        let segments: Vec<Segment<'_>> = text.split('.').map(segment).collect::<Option<_>>()?;
        let stacked = segments.windows(2).any(|pair| {
            matches!(
                pair,
                [Segment::Many, Segment::One | Segment::Many] | [Segment::One, Segment::Many]
            )
        });
        (!stacked).then(|| Self(text.to_owned()))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }

    #[must_use]
    pub fn is_wildcard(&self) -> bool {
        self.0.contains('*')
    }

    #[must_use]
    pub fn matches(&self, name: &str) -> bool {
        let parts: Vec<&str> = name.split('.').collect();
        let mut reached = vec![false; parts.len() + 1];
        reached[0] = true;
        for wanted in self.0.split('.').filter_map(segment) {
            let mut next = vec![false; parts.len() + 1];
            let mut open = false;
            for (at, part) in parts.iter().enumerate() {
                open |= reached[at];
                next[at + 1] = match wanted {
                    Segment::Many => open,
                    Segment::One => reached[at],
                    Segment::Named(name) => reached[at] && name == *part,
                };
            }
            reached = next;
        }
        reached[parts.len()]
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IgnoredImport {
    pub importer: ModuleExpression,
    pub imported: ModuleExpression,
}

impl IgnoredImport {
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        let (before, after) = text.split_once("->")?;
        Some(Self {
            importer: ModuleExpression::parse(before.trim())?,
            imported: ModuleExpression::parse(after.trim())?,
        })
    }
}
