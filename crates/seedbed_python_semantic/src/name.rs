use std::borrow::Cow;
use std::collections::HashMap;

use crate::id::NameId;

#[derive(Default)]
pub(crate) struct Names {
    texts: Vec<String>,
    ids: HashMap<String, NameId>,
}

impl Names {
    pub(crate) fn intern(&mut self, text: &str) -> NameId {
        if let Some(id) = self.ids.get(text) {
            return *id;
        }
        let id = NameId::new(self.texts.len());
        self.texts.push(text.to_owned());
        self.ids.insert(text.to_owned(), id);
        id
    }

    pub(crate) fn find(&self, text: &str) -> Option<NameId> {
        self.ids.get(text).copied()
    }

    pub(crate) fn text(&self, id: NameId) -> &str {
        &self.texts[id.at()]
    }
}

pub(crate) fn is_private(name: &str) -> bool {
    name.starts_with("__") && !name.ends_with("__")
}

pub(crate) fn mangle<'name>(name: &'name str, class: &str) -> Cow<'name, str> {
    let class = class.trim_start_matches('_');
    if !is_private(name) || class.is_empty() {
        return Cow::Borrowed(name);
    }
    Cow::Owned(format!("_{class}{name}"))
}
