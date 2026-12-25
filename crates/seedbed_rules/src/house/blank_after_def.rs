use seedbed_python::{NodeId, TextRange, TokenKind};

use crate::diagnostic::Diagnostics;
use crate::house::spacing::line_ends;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(crate) const BLANK_AFTER_DEF: Rule = Rule {
    name: "blank-after-def",
    summary: "blank lines between a signature and the first statement of the body",
    advice: "start the body on the line after the signature",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for function in file.ast.functions() {
        let Some(blank) = opening_blank(file, function) else {
            continue;
        };
        let name = file.ast.function_name(function).unwrap_or_default();
        let message = format!("'{name}' opens on a blank line; the body starts at the signature");
        let range = TextRange {
            start: blank,
            end: blank,
        };
        let subject = file.ast.dotted_name(function).unwrap_or_default();
        found.push_range_named(&file.place, range, &subject, message);
    }
}

fn opening_blank(file: &FileContext<'_>, function: NodeId) -> Option<usize> {
    let first = *file.ast.blocks(function).first()?.statements.first()?;
    let start = file.ast.statement_start(first);
    let signature = signature_end(file, start)?;
    let gap = file.ast.source().get(signature..start)?;
    let mut ends = line_ends(gap.as_bytes());
    let mut from = ends.next()? + 1;
    for end in ends {
        if gap.get(from..=end)?.trim().is_empty() {
            return Some(signature + from);
        }
        from = end + 1;
    }
    None
}

fn signature_end(file: &FileContext<'_>, body: usize) -> Option<usize> {
    let tokens = file.ast.tokens();
    let before = tokens.partition_point(|token| token.range.start < body);
    tokens[..before]
        .iter()
        .rev()
        .find(|token| token.kind == TokenKind::Colon)
        .map(|token| token.range.end)
}
