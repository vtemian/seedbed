macro_rules! identifier {
    ($visibility:vis $($name:ident),+) => {
        $(
            #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
            $visibility struct $name(u32);

            impl $name {
                pub(crate) fn new(at: usize) -> Self {
                    Self(u32::try_from(at).unwrap_or(u32::MAX))
                }

                pub(crate) fn at(self) -> usize {
                    position(self.0)
                }
            }
        )+
    };
}

identifier!(
    pub NameId,
    ScopeId,
    SymbolId,
    BindingId,
    ReferenceId,
    ImportId,
    QuotedId
);
identifier!(pub(crate) BranchId, GroupId);

pub(crate) fn position(index: u32) -> usize {
    usize::try_from(index).unwrap_or(usize::MAX)
}
