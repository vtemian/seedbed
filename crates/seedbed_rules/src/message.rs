use std::ops::Range;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Number {
    Line,
    AboveMaximum,
    BelowMinimum,
}

#[derive(Clone)]
pub struct Mark {
    pub number: Number,
    pub range: Range<usize>,
}

#[derive(Clone, Default)]
pub struct Message {
    pub(crate) text: String,
    pub(crate) marks: Vec<Mark>,
}

impl From<String> for Message {
    fn from(text: String) -> Self {
        Self {
            text,
            marks: Vec::new(),
        }
    }
}

impl Message {
    #[must_use]
    pub fn text(mut self, text: &str) -> Self {
        self.text.push_str(text);
        self
    }

    #[must_use]
    pub fn line(self, before: &str, line: usize) -> Self {
        self.marked(Number::Line, before, line)
    }

    #[must_use]
    pub fn above_maximum(self, count: usize) -> Self {
        self.marked(Number::AboveMaximum, "", count)
    }

    #[must_use]
    pub fn below_minimum(self, count: usize) -> Self {
        self.marked(Number::BelowMinimum, "", count)
    }

    fn marked(mut self, number: Number, before: &str, count: usize) -> Self {
        let start = self.text.len();
        self.text.push_str(before);
        self.text.push_str(&count.to_string());
        self.marks.push(Mark {
            number,
            range: start..self.text.len(),
        });
        self
    }
}
