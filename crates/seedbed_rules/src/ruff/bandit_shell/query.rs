pub(super) fn is_query(text: &str) -> bool {
    let has_tail = ["from", "values", "set"]
        .iter()
        .any(|tail| contains_ignoring_case(text, tail));
    if !has_tail {
        return false;
    }
    let text: Vec<char> = text.chars().map(folded).collect();
    is_around(&text, "select", "from")
        || is_around(&text, "insert", "values")
        || is_around(&text, "replace", "values")
        || is_around(&text, "update", "set")
        || is_delete(&text)
}

fn contains_ignoring_case(text: &str, word: &str) -> bool {
    let (text, word) = (text.as_bytes(), word.as_bytes());
    text.windows(word.len())
        .any(|window| window.eq_ignore_ascii_case(word))
        || !text.is_ascii()
}

fn folded(character: char) -> char {
    if character == '\u{17f}' {
        's'
    } else {
        character.to_ascii_lowercase()
    }
}

fn is_word_at(text: &[char], at: usize, word: &str) -> bool {
    word.chars()
        .enumerate()
        .all(|(offset, expected)| text.get(at + offset) == Some(&expected))
}

fn is_space_at(text: &[char], at: usize) -> bool {
    text.get(at)
        .is_some_and(|character| character.is_whitespace())
}

fn head(text: &[char], word: &str) -> Option<usize> {
    let starts_word = |at: usize| {
        at.checked_sub(1)
            .and_then(|before| text.get(before))
            .is_none_or(|before| !before.is_alphanumeric() && *before != '_')
    };
    (0..text.len())
        .find(|at| {
            is_word_at(text, *at, word) && starts_word(*at) && is_space_at(text, at + word.len())
        })
        .map(|at| at + word.len())
}

fn is_around(text: &[char], first: &str, last: &str) -> bool {
    head(text, first).is_some_and(|end| {
        (end + 2..text.len()).any(|at| {
            is_word_at(text, at, last)
                && is_space_at(text, at - 1)
                && is_space_at(text, at + last.len())
        })
    })
}

fn is_delete(text: &[char]) -> bool {
    let mut at = 0;
    while let Some(end) = head(text.get(at..).unwrap_or_default(), "delete") {
        let mut next = at + end;
        while is_space_at(text, next) {
            next += 1;
        }
        if is_word_at(text, next, "from") && is_space_at(text, next + 4) {
            return true;
        }
        at = next;
    }
    false
}
