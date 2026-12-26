use std::iter;

const BYTE_ORDER_MARK: &str = "\u{feff}";

#[derive(Clone, Copy)]
pub(super) struct PhysicalLine<'source> {
    pub(super) start: usize,
    pub(super) text: &'source str,
}

impl PhysicalLine<'_> {
    pub(super) fn end(self) -> usize {
        self.start + self.text.len()
    }

    pub(super) fn indentation(self) -> usize {
        self.text
            .bytes()
            .take_while(|byte| matches!(byte, b' ' | b'\t' | 0x0c))
            .count()
    }
}

pub(super) fn of(source: &str) -> impl Iterator<Item = PhysicalLine<'_>> {
    let mut start = if source.starts_with(BYTE_ORDER_MARK) {
        BYTE_ORDER_MARK.len()
    } else {
        0
    };
    iter::from_fn(move || {
        let rest = source.get(start..).filter(|rest| !rest.is_empty())?;
        let length = rest.find(['\n', '\r']).unwrap_or(rest.len());
        let (text, ending) = rest.split_at_checked(length)?;
        let line = PhysicalLine { start, text };
        let width = if ending.starts_with("\r\n") {
            2
        } else {
            ending.len().min(1)
        };
        start += length + width;
        Some(line)
    })
}
