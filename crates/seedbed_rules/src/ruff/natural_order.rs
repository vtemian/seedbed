use std::cmp::Ordering;
use std::str::Chars;

struct Reader<'text> {
    characters: Chars<'text>,
}

impl Reader<'_> {
    fn next(&mut self) -> Option<char> {
        self.characters.next()
    }

    fn visible(&mut self, mut current: Option<char>) -> Option<char> {
        while current.is_some_and(char::is_whitespace) {
            current = self.next();
        }
        current
    }
}

fn digit(character: Option<char>) -> Option<u32> {
    character.and_then(|character| character.to_digit(10))
}

pub(super) fn compare(left: &str, right: &str) -> Ordering {
    let mut left = Reader {
        characters: left.chars(),
    };
    let mut right = Reader {
        characters: right.chars(),
    };
    let (mut first, mut second) = (left.next(), right.next());
    loop {
        (first, second) = (left.visible(first), right.visible(second));
        let (Some(one), Some(other)) = (first, second) else {
            return first.is_some().cmp(&second.is_some());
        };
        let (Some(one_digit), Some(other_digit)) = (digit(first), digit(second)) else {
            let order = one.cmp(&other);
            if order != Ordering::Equal {
                return order;
            }
            (first, second) = (left.next(), right.next());
            continue;
        };
        let is_left_aligned = one_digit == 0 || other_digit == 0;
        let mut order = one_digit.cmp(&other_digit);
        loop {
            if is_left_aligned && order != Ordering::Equal {
                return order;
            }
            (first, second) = (left.next(), right.next());
            match (digit(first), digit(second)) {
                (Some(one), Some(other)) => order = order.then(one.cmp(&other)),
                (Some(_), None) => return Ordering::Greater,
                (None, Some(_)) => return Ordering::Less,
                (None, None) => break,
            }
        }
        if order != Ordering::Equal {
            return order;
        }
    }
}

#[cfg(test)]
mod tests {
    use std::cmp::Ordering;

    use super::compare;

    #[test]
    fn digit_runs_compare_as_numbers_unless_led_by_zero() {
        assert_eq!(compare("a2", "a10"), Ordering::Less);
        assert_eq!(compare("a02", "a1"), Ordering::Less);
        assert_eq!(compare("a10b", "a10a"), Ordering::Greater);
        assert_eq!(compare("a", "a"), Ordering::Equal);
        assert_eq!(compare("a", "ab"), Ordering::Less);
    }
}
