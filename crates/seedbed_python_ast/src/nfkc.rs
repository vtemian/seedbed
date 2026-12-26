mod table;

use std::borrow::Cow;

const SYLLABLES: u32 = 0xAC00;
const LEADS: u32 = 0x1100;
const VOWELS: u32 = 0x1161;
const TAILS: u32 = 0x11A7;
const LEAD_COUNT: u32 = 19;
const VOWEL_COUNT: u32 = 21;
const TAIL_COUNT: u32 = 28;

pub(crate) fn normalized(name: &str) -> Cow<'_, str> {
    if name.is_ascii() {
        return Cow::Borrowed(name);
    }
    let found = composed(decomposed(name));
    if found == name {
        Cow::Borrowed(name)
    } else {
        Cow::Owned(found)
    }
}

fn decomposed(name: &str) -> Vec<(u8, char)> {
    let mut found = Vec::new();
    for character in name.chars() {
        if let Ok(at) = table::DECOMPOSED.binary_search_by_key(&character, |row| row.0) {
            found.extend(table::DECOMPOSED[at].1.chars());
        } else if let Some(parts) = syllable_parts(character) {
            found.extend(parts.into_iter().flatten());
        } else {
            found.push(character);
        }
    }
    let mut found: Vec<(u8, char)> = found.into_iter().map(|one| (class(one), one)).collect();
    for run in found.chunk_by_mut(|left, right| left.0 != 0 && right.0 != 0) {
        run.sort_by_key(|(class, _)| *class);
    }
    found
}

fn composed(parts: Vec<(u8, char)>) -> String {
    let mut found: Vec<char> = Vec::with_capacity(parts.len());
    let mut starter = None;
    let mut last_class = None;
    for (class, character) in parts {
        let is_blocked = last_class.is_some_and(|last| last == 0 || last >= class);
        if let Some(at) = starter
            && !is_blocked
            && let Some(joined) = pair(found[at], character)
        {
            found[at] = joined;
            continue;
        }
        if class == 0 {
            starter = Some(found.len());
            last_class = None;
        } else {
            last_class = Some(class);
        }
        found.push(character);
    }
    found.into_iter().collect()
}

fn class(character: char) -> u8 {
    let at = table::CLASSES.partition_point(|row| row.1 < character);
    let row = table::CLASSES.get(at).filter(|row| row.0 <= character);
    row.map_or(0, |row| row.2)
}

fn pair(first: char, second: char) -> Option<char> {
    if let Some(syllable) = syllable(first, second) {
        return Some(syllable);
    }
    let rows = table::COMPOSED;
    let at = rows.binary_search_by_key(&(first, second), |row| (row.0, row.1));
    at.ok().map(|at| rows[at].2)
}

fn index(character: char, first: u32, count: u32) -> Option<u32> {
    let index = u32::from(character).checked_sub(first)?;
    (index < count).then_some(index)
}

fn syllable_parts(character: char) -> Option<[Option<char>; 3]> {
    let count = LEAD_COUNT * VOWEL_COUNT * TAIL_COUNT;
    let index = index(character, SYLLABLES, count)?;
    let tail = index % TAIL_COUNT;
    let vowel = index / TAIL_COUNT % VOWEL_COUNT;
    let lead = index / TAIL_COUNT / VOWEL_COUNT;
    Some([
        char::from_u32(LEADS + lead),
        char::from_u32(VOWELS + vowel),
        char::from_u32(TAILS + tail).filter(|_| tail > 0),
    ])
}

fn syllable(first: char, second: char) -> Option<char> {
    if let Some(lead) = index(first, LEADS, LEAD_COUNT) {
        let vowel = index(second, VOWELS, VOWEL_COUNT)?;
        return char::from_u32(SYLLABLES + (lead * VOWEL_COUNT + vowel) * TAIL_COUNT);
    }
    let count = LEAD_COUNT * VOWEL_COUNT * TAIL_COUNT;
    index(first, SYLLABLES, count).filter(|index| index % TAIL_COUNT == 0)?;
    let tail = index(second, TAILS, TAIL_COUNT).filter(|tail| *tail > 0)?;
    char::from_u32(u32::from(first) + tail)
}

#[cfg(test)]
mod tests {
    use super::normalized;

    #[test]
    fn names_take_their_nfkc_form() {
        for (written, expected) in [
            ("plain_1", "plain_1"),
            ("\u{fb01}", "fi"),
            ("\u{1d49e}", "C"),
            ("e\u{301}", "\u{e9}"),
            ("\u{e9}", "\u{e9}"),
            ("a\u{302}\u{301}", "\u{1ea5}"),
            ("a\u{301}\u{323}", "\u{1ea1}\u{301}"),
            ("\u{1100}\u{1161}\u{11a8}", "\u{ac01}"),
            ("\u{ac00}\u{11a8}", "\u{ac01}"),
            ("\u{ac01}", "\u{ac01}"),
            ("\u{958}", "\u{915}\u{93c}"),
            ("a.\u{fb01}", "a.fi"),
        ] {
            assert_eq!(normalized(written), expected, "{written:?}");
        }
    }
}
