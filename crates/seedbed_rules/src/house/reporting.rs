use seedbed_python::NodeId;
use seedbed_python_ast::Ast;

use crate::diagnostic::Diagnostics;
use crate::run::FileContext;

pub(super) fn on_one_line(ast: &Ast, node: NodeId) -> String {
    let text = ast.text(ast.range(node));
    if !text.contains(['\r', '\n']) {
        return text.to_owned();
    }
    let lines: Vec<&str> = text.lines().map(str::trim).collect();
    lines.join(" ")
}

pub(super) fn report(
    found: &mut Diagnostics,
    file: &FileContext<'_>,
    node: NodeId,
    message: String,
) {
    match file.ast.enclosing_dotted_name(node) {
        Some(subject) => found.push_named(file, node, &subject, message),
        None => found.push(file, node, message),
    }
}

pub(super) fn repr(text: &str) -> String {
    let quote = if text.contains('\'') && !text.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut shown = String::from(quote);
    for character in text.chars() {
        escape(&mut shown, character, quote);
    }
    shown.push(quote);
    shown
}

fn escape(shown: &mut String, character: char, quote: char) {
    match character {
        '\t' => shown.push_str("\\t"),
        '\n' => shown.push_str("\\n"),
        '\r' => shown.push_str("\\r"),
        '\\' => shown.push_str("\\\\"),
        other if other == quote => {
            shown.push('\\');
            shown.push(other);
        }
        other if is_printable(other) => shown.push(other),
        other => shown.push_str(&code_escape(u32::from(other))),
    }
}

fn is_printable(character: char) -> bool {
    if character.is_ascii() {
        return (' '..='~').contains(&character);
    }
    format!("a{character}").escape_debug().count() == 2
}

fn code_escape(code: u32) -> String {
    match code {
        0..=0xff => format!("\\x{code:02x}"),
        0x100..=0xffff => format!("\\u{code:04x}"),
        _ => format!("\\U{code:08x}"),
    }
}

#[cfg(test)]
mod tests {
    use super::repr;

    #[test]
    fn quotes_and_escapes_as_python_does() {
        assert_eq!(repr("a\tb\\"), "'a\\tb\\\\'");
        assert_eq!(repr("it's"), "\"it's\"");
        assert_eq!(repr("it's \"x\""), "'it\\'s \"x\"'");
        assert_eq!(
            repr("é e\u{301} \u{a0}\u{200b}\u{1}"),
            "'é e\u{301} \\xa0\\u200b\\x01'"
        );
    }
}
