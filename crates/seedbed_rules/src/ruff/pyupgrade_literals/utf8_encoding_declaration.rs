use seedbed_python_ast::Comment;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UTF8_ENCODING_DECLARATION: Rule = Rule {
    name: "utf8-encoding-declaration",
    summary: "a declaration of the UTF-8 encoding",
    advice: "remove the comment",
    origin: Origin::Ruff("UP009"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Coding {
    Utf8,
    Other,
    Absent,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let source = file.ast.source();
    if !source.contains("coding") {
        return;
    }
    let comments = file.ast.comments();
    let mut seen = leading(source, &comments).skip_while(|(coding, _)| *coding == Coding::Absent);
    let Some((Coding::Utf8, comment)) = seen.next() else {
        return;
    };
    if comment.line > 2 {
        return;
    }
    let after = [seen.next(), seen.next()].map(|next| next.map(|(coding, _)| coding));
    if matches!(
        after,
        [Some(Coding::Other), _] | [Some(Coding::Absent), Some(Coding::Other)]
    ) {
        return;
    }
    let message = "a UTF-8 encoding declaration is unnecessary".to_owned();
    found.push_range(&file.place, comment.range, message);
}

fn leading<'found>(
    source: &'found str,
    comments: &'found [Comment<'found>],
) -> impl Iterator<Item = (Coding, &'found Comment<'found>)> {
    let mut end = if source.starts_with('\u{feff}') {
        '\u{feff}'.len_utf8()
    } else {
        0
    };
    comments.iter().map_while(move |comment| {
        let between = source.get(end..comment.range.start)?;
        end = comment.range.end;
        between
            .trim()
            .is_empty()
            .then(|| (coding(comment.text), comment))
    })
}

fn coding(comment: &str) -> Coding {
    let name = comment
        .match_indices("coding")
        .find_map(|(at, word)| declared(comment.get(at + word.len()..)?));
    match name {
        Some("utf8" | "utf-8") => Coding::Utf8,
        Some(_) => Coding::Other,
        None => Coding::Absent,
    }
}

fn declared(after: &str) -> Option<&str> {
    let value = after
        .strip_prefix([':', '='])?
        .trim_start_matches([' ', '\t']);
    let is_name = |byte: u8| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_' | b'.');
    let length = value.bytes().take_while(|byte| is_name(*byte)).count();
    value.get(..length).filter(|name| !name.is_empty())
}
