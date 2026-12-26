const DEFERRED_ANNOTATIONS: u32 = 14;
const TYPED_DICT_KEYWORDS_REMOVED: u32 = 13;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dialect {
    pub stub: bool,
    pub minor: u32,
}

impl Dialect {
    #[must_use]
    pub fn module(minor: u32) -> Self {
        Self { stub: false, minor }
    }

    #[must_use]
    pub fn stub(minor: u32) -> Self {
        Self { stub: true, minor }
    }

    pub(crate) fn defers_annotations(self) -> bool {
        self.stub || self.minor >= DEFERRED_ANNOTATIONS
    }

    pub(crate) fn has_typed_dict_keywords(self) -> bool {
        self.minor < TYPED_DICT_KEYWORDS_REMOVED
    }
}
