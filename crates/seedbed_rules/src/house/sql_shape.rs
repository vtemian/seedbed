use crate::house::sql_text::is_space;

pub(super) const HOLE: char = '\u{fffc}';
const OBJECTS: [&str; 11] = [
    "TABLE",
    "INDEX",
    "SCHEMA",
    "DATABASE",
    "TYPE",
    "EXTENSION",
    "VIEW",
    "SEQUENCE",
    "FUNCTION",
    "TRIGGER",
    "ROLE",
];

pub(super) fn is_sql(text: &str) -> bool {
    let text = text.trim_start_matches(is_space);
    selects(text)
        || pair(text, "INSERT", "INTO")
        || pair(text, "DELETE", "FROM")
        || pair(text, "TRUNCATE", "TABLE")
        || updates(text)
        || defines(text)
        || listens(text)
}

fn keyword<'text>(text: &'text str, word: &str) -> Option<&'text str> {
    let head = text.get(..word.len())?;
    let rest = text.get(word.len()..)?;
    head.eq_ignore_ascii_case(word).then_some(rest)
}

fn whole<'text>(text: &'text str, word: &str) -> Option<&'text str> {
    keyword(text, word).filter(|rest| !rest.starts_with(is_word))
}

fn is_word(character: char) -> bool {
    character.is_alphanumeric() || character == '_'
}

fn spaced(text: &str) -> Option<&str> {
    let rest = text.trim_start_matches(is_space);
    (rest.len() < text.len()).then_some(rest)
}

fn after<'text>(text: &'text str, word: &str) -> Option<&'text str> {
    spaced(keyword(text, word)?)
}

fn pair(text: &str, first: &str, second: &str) -> bool {
    after(text, first).is_some_and(|rest| whole(rest, second).is_some())
}

fn selects(text: &str) -> bool {
    let Some(rest) = after(text, "SELECT") else {
        return false;
    };
    selects_from(rest) || after(rest, "DISTINCT").is_some_and(selects_from) || selects_bare(rest)
}

fn selects_from(text: &str) -> bool {
    let listed = text.strip_prefix('*').or_else(|| columns(text));
    let from = listed.and_then(spaced);
    from.is_some_and(|from| whole(from, "FROM").is_some()) || selects_star(text)
}

fn selects_star(text: &str) -> bool {
    text.strip_prefix('*').is_some_and(|rest| {
        rest.is_empty() || rest.starts_with(|next| is_space(next) || matches!(next, ',' | ';'))
    })
}

fn columns(text: &str) -> Option<&str> {
    let mut rest = column(text)?;
    while let Some(next) = rest.trim_start_matches(is_space).strip_prefix(',') {
        let Some(after_next) = column(next.trim_start_matches(is_space)) else {
            break;
        };
        rest = after_next;
    }
    Some(rest)
}

fn column(text: &str) -> Option<&str> {
    let rest = text.trim_start_matches(|next| is_word(next) || matches!(next, '.' | '"' | HOLE));
    if rest.len() == text.len() {
        return None;
    }
    let called = rest
        .strip_prefix('(')
        .and_then(|inside| inside.split_once(')'));
    Some(called.map_or(rest, |(_, after_call)| after_call))
}

fn selects_bare(text: &str) -> bool {
    if let Some(rest) = text.strip_prefix(HOLE) {
        let rest = rest.trim_start_matches(is_space);
        return rest.is_empty()
            || rest.starts_with(';')
            || ["WHERE", "ORDER", "LIMIT"]
                .iter()
                .any(|word| whole(rest, word).is_some());
    }
    let rest = text.trim_start_matches(char::is_numeric);
    rest.len() < text.len() && (rest.is_empty() || rest.starts_with(is_space))
}

fn updates(text: &str) -> bool {
    let Some(rest) = after(text, "UPDATE") else {
        return false;
    };
    let tail = rest.trim_start_matches(|next| !is_space(next));
    let set = (tail.len() < rest.len()).then(|| spaced(tail)).flatten();
    set.is_some_and(|set| whole(set, "SET").is_some())
}

fn defines(text: &str) -> bool {
    let verb = ["CREATE", "ALTER", "DROP"]
        .iter()
        .find_map(|verb| after(text, verb));
    let Some(mut rest) = verb else {
        return false;
    };
    rest = after(rest, "OR")
        .and_then(|next| after(next, "REPLACE"))
        .unwrap_or(rest);
    rest = after(rest, "UNIQUE").unwrap_or(rest);
    OBJECTS.iter().any(|object| whole(rest, object).is_some())
}

fn listens(text: &str) -> bool {
    let Some(rest) = text.strip_prefix("LISTEN").and_then(spaced) else {
        return false;
    };
    let statement = rest.trim_end_matches(is_space);
    let channel = statement.strip_suffix(';').unwrap_or(statement);
    let channel = channel.trim_end_matches(is_space);
    !channel.is_empty() && !channel.contains(is_space)
}
