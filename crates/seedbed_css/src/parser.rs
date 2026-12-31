use crate::{
    CssAction, CssBranch, CssKind, CssLinks, CssNodeKind, Row, Token, action, classify,
    component_links, is_important, open_group, tokenize,
};
use alloc::vec::Vec;

#[derive(Clone, Copy)]
struct CssMark {
    kind: CssBranch,
    start: usize,
    first: usize,
}

struct CssBuild {
    slots: Vec<CssMark>,
    depth: usize,
    rows: Vec<Row>,
}

impl CssBuild {
    fn empty() -> Self {
        Self {
            slots: Vec::new(),
            depth: 0,
            rows: Vec::new(),
        }
    }

    fn at_depth(&self, offset: usize) -> CssBranch {
        if offset >= self.depth {
            return CssBranch::Stylesheet;
        }
        self.slots[self.depth - 1 - offset].kind
    }

    fn begin_mark(&mut self, kind: CssBranch, start: usize) {
        let mark = CssMark {
            kind,
            start,
            first: self.rows.len(),
        };
        if self.depth < self.slots.len() {
            self.slots[self.depth] = mark;
        } else {
            self.slots.push(mark);
        }
        self.depth += 1;
    }

    fn leaf(&mut self, t: Token) {
        self.rows.push(Row {
            kind: CssNodeKind::Leaf(t.kind),
            start: t.start,
            stop: t.stop,
            first: self.rows.len(),
        });
    }

    fn end_mark(&mut self, stop: usize, block: bool) {
        if self.depth == 0 {
            return;
        }
        self.depth -= 1;
        let mark = self.slots[self.depth];
        let kind = if !block && mark.kind == CssBranch::QualifiedRule {
            CssBranch::Invalid
        } else {
            mark.kind
        };
        self.rows.push(Row {
            kind: CssNodeKind::Branch(kind),
            start: mark.start,
            stop,
            first: mark.first,
        });
    }

    fn finish_item(&mut self, stop: usize) {
        match self.at_depth(0) {
            CssBranch::Block | CssBranch::Stylesheet => {}
            CssBranch::Value | CssBranch::Important => {
                self.end_mark(stop, false);
                self.end_mark(stop, false);
            }
            CssBranch::AtRule
            | CssBranch::QualifiedRule
            | CssBranch::Declaration
            | CssBranch::FunctionValue
            | CssBranch::Parens
            | CssBranch::Brackets
            | CssBranch::Curly
            | CssBranch::Invalid => self.end_mark(stop, false),
        }
    }

    fn shift(&mut self, t: Token) {
        if let Some(group) = open_group(self.at_depth(0), t.kind) {
            self.begin_mark(group, t.start);
        }
        self.leaf(t);
    }

    fn act(&mut self, source: &[u8], tokens: &[Token], table: &CssLinks, i: usize) {
        let t = tokens[i];
        let top = self.at_depth(0);
        match action(top, self.at_depth(1), t.kind) {
            CssAction::Shift => self.shift(t),
            CssAction::Close | CssAction::EndAtRule => {
                self.leaf(t);
                self.end_mark(t.stop, false);
            }
            CssAction::CloseBlock => {
                self.finish_item(t.start);
                self.leaf(t);
                self.end_mark(t.stop, false);
                self.end_mark(t.stop, true);
            }
            CssAction::Separator => {
                self.finish_item(t.start);
                self.leaf(t);
            }
            CssAction::Value => {
                self.leaf(t);
                self.begin_mark(CssBranch::Value, t.stop);
            }
            CssAction::Priority => {
                if is_important(source, tokens, i) {
                    self.end_mark(t.start, false);
                    self.begin_mark(CssBranch::Important, t.start);
                }
                self.leaf(t);
            }
            CssAction::Start => {
                let kind = classify(source, tokens, table, i, top == CssBranch::Block);
                self.begin_mark(kind, t.start);
                self.shift(t);
            }
        }
    }

    fn walk(&mut self, source: &[u8], tokens: &[Token], table: &CssLinks) {
        let mut i = 0;
        while i < tokens.len() {
            if tokens[i].kind == CssKind::Eof {
                return;
            }
            self.act(source, tokens, table, i);
            i += 1;
        }
    }

    fn drain(&mut self, size: usize) {
        let mut block = false;
        while self.depth > 0 {
            let top = self.at_depth(0);
            self.end_mark(size, block);
            block = top == CssBranch::Block;
        }
    }

    fn trailer(&mut self, size: usize) {
        self.leaf(Token {
            kind: CssKind::Eof,
            start: size,
            stop: size,
        });
        self.rows.push(Row {
            kind: CssNodeKind::Branch(CssBranch::Stylesheet),
            start: 0,
            stop: size,
            first: 0,
        });
    }
}

#[must_use]
pub fn parse(source: &[u8]) -> Vec<Row> {
    let mut state = CssBuild::empty();
    {
        let tokens = tokenize(source);
        let table = component_links(&tokens);
        state.walk(source, &tokens, &table);
    }
    state.drain(source.len());
    state.trailer(source.len());
    state.rows
}

#[cfg(test)]
mod tests {
    use super::{CssBranch as B, CssKind as K, CssNodeKind, Row, parse};
    use crate::check;
    use CssNodeKind::{Branch, Leaf};

    fn row(r: Row, kind: CssNodeKind, start: usize, stop: usize, first: usize) {
        assert!(r.kind == kind);
        assert_eq!((r.start, r.stop, r.first), (start, stop, first));
    }

    #[test]
    fn stylesheet_trailer_and_unfinished_rule() {
        let empty = parse(b"");
        assert_eq!(empty.len(), 2);
        row(empty[0], Leaf(K::Eof), 0, 0, 0);
        row(empty[1], Branch(B::Stylesheet), 0, 0, 0);
        let rows = parse(b"a(");
        assert!(check(&rows, 2));
        row(rows[0], Leaf(K::Function), 0, 2, 0);
        row(rows[1], Branch(B::FunctionValue), 0, 2, 0);
        row(rows[2], Branch(B::Invalid), 0, 2, 0);
    }

    #[test]
    fn mismatches_stay_inside_the_group_until_recovery() {
        let rows = parse(b"a{p:f([)]");
        assert!(check(&rows, 9));
        assert_eq!(rows.len(), 16);
        row(rows[6], Leaf(K::CloseParen), 7, 8, 6);
        row(rows[7], Leaf(K::CloseBracket), 8, 9, 7);
        row(rows[8], Branch(B::Brackets), 6, 9, 5);
        row(rows[9], Branch(B::FunctionValue), 4, 9, 4);
        row(rows[10], Branch(B::Value), 4, 9, 4);
        row(rows[11], Branch(B::Declaration), 2, 9, 2);
        row(rows[12], Branch(B::Block), 1, 9, 1);
        row(rows[13], Branch(B::QualifiedRule), 0, 9, 0);
        row(rows[14], Leaf(K::Eof), 9, 9, 14);
        row(rows[15], Branch(B::Stylesheet), 0, 9, 0);
    }

    #[test]
    fn semicolon_ownership_and_empty_value() {
        let rows = parse(b"a{@z;x:;}");
        assert!(check(&rows, 9));
        row(rows[3], Leaf(K::Semicolon), 4, 5, 3);
        row(rows[4], Branch(B::AtRule), 2, 5, 2);
        row(rows[7], Branch(B::Value), 7, 7, 7);
        row(rows[8], Branch(B::Declaration), 5, 7, 5);
        row(rows[9], Leaf(K::Semicolon), 7, 8, 9);
    }

    #[test]
    fn nesting_and_priority_after_a_custom_value() {
        let src = b"a{--v:1{}2;b:hover{}x:f(!important);y:!important}";
        let rows = parse(src);
        assert!(check(&rows, src.len()));
        let branches = rows.iter().filter_map(|r| match r.kind {
            Branch(k) => Some(k),
            Leaf(_) => None,
        });
        assert!(branches.eq([
            B::Curly,
            B::Value,
            B::Declaration,
            B::Block,
            B::QualifiedRule,
            B::FunctionValue,
            B::Value,
            B::Declaration,
            B::Value,
            B::Important,
            B::Declaration,
            B::Block,
            B::QualifiedRule,
            B::Stylesheet,
        ]));
    }

    #[test]
    fn unfinished_blocks_reach_the_row_bound() {
        let src = [b'{'; 4096];
        let rows = parse(&src);
        assert!(check(&rows, src.len()));
        assert_eq!(rows.len(), 3 * src.len() + 2);
        for i in 0..src.len() {
            let j = src.len() - i - 1;
            let k = src.len() + 2 * i;
            row(rows[k], Branch(B::Block), j, src.len(), j);
            row(rows[k + 1], Branch(B::QualifiedRule), j, src.len(), j);
        }
    }
}
