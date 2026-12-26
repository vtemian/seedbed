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

pub(crate) fn reported_range(quoted: &[Quoted], within: QuotedId, range: TextRange) -> TextRange {
    let mut range = range;
    let mut within = Some(within);
    while let Some(id) = within {
        let quoted = &quoted[id.at()];
        let annotation = &quoted.annotation;
        range = annotation
            .rewritten()
            .unwrap_or_else(|| annotation.place(range));
        within = quoted.place.quoted;
    }
    range
}

pub(crate) fn verbatim_range(
    quoted: &[Quoted],
    within: QuotedId,
    range: TextRange,
) -> Option<TextRange> {
    let mut next = Some(within);
    while let Some(id) = next {
        let quoted = &quoted[id.at()];
        if quoted.annotation.rewritten().is_some() {
            return None;
        }
        next = quoted.place.quoted;
    }
    Some(file_range(quoted, Some(within), range))
}
