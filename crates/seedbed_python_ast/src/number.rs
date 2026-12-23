use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Integer {
    limbs: Vec<u32>,
}

impl Integer {
    pub(crate) fn read(text: &str) -> Self {
        let digits = text.trim_start_matches('0');
        let mut limbs = match digits.chars().next() {
            Some('x' | 'X') => packed(digits, 4),
            Some('o' | 'O') => packed(digits, 3),
            Some('b' | 'B') => packed(digits, 1),
            Some(_) | None => decimal(digits),
        };
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        Self { limbs }
    }

    #[must_use]
    pub fn small(&self) -> Option<u64> {
        match self.limbs.as_slice() {
            [] => Some(0),
            [low] => Some(u64::from(*low)),
            [low, high] => Some(u64::from(*high) << 32 | u64::from(*low)),
            _ => None,
        }
    }
}

impl fmt::LowerHex for Integer {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some((first, rest)) = self.limbs.split_last() else {
            return formatter.write_str("0");
        };
        write!(formatter, "{first:x}")?;
        for limb in rest.iter().rev() {
            write!(formatter, "{limb:08x}")?;
        }
        Ok(())
    }
}

fn packed(digits: &str, width: u32) -> Vec<u32> {
    let mut limbs = Vec::new();
    let mut waiting = 0;
    let mut bits = 0;
    let values = digits.chars().rev().filter_map(|digit| digit.to_digit(16));
    for value in values.take(count(digits)) {
        waiting |= u64::from(value) << bits;
        bits += width;
        if bits >= 32 {
            limbs.push(low(waiting));
            waiting >>= 32;
            bits -= 32;
        }
    }
    limbs.push(low(waiting));
    limbs
}

fn count(digits: &str) -> usize {
    digits
        .chars()
        .skip(1)
        .filter(char::is_ascii_hexdigit)
        .count()
}

fn decimal(digits: &str) -> Vec<u32> {
    let mut limbs = Vec::new();
    for digit in digits.chars().filter_map(|digit| digit.to_digit(10)) {
        let mut carry = u64::from(digit);
        for limb in &mut limbs {
            carry += u64::from(*limb) * 10;
            *limb = low(carry);
            carry >>= 32;
        }
        if carry > 0 {
            limbs.push(low(carry));
        }
    }
    limbs
}

fn low(value: u64) -> u32 {
    u32::try_from(value & u64::from(u32::MAX)).unwrap_or_default()
}

pub(crate) fn float(text: &str) -> f64 {
    text.replace('_', "").parse().unwrap_or_default()
}

pub(crate) fn imaginary(text: &str) -> f64 {
    float(text.trim_end_matches(['j', 'J']))
}
