use seedbed_python::TextRange;
use seedbed_python_ast::Annotation;

use crate::id::QuotedId;
use crate::scope::Place;

pub struct Quoted {
    pub place: Place,
    pub annotation: Annotation,
}

pub(crate) fn file_range(
    quoted: &[Quoted],
    within: Option<QuotedId>,
    range: TextRange,
) -> TextRange {
    let mut range = range;
    let mut within = within;
    while let Some(id) = within {
        let quoted = &quoted[id.at()];
        range = quoted.annotation.place(range);
        within = quoted.place.quoted;
    }
    range
}
