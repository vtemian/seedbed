use super::big::{Big, doubled, less, nearest, scaled, small, tens};

const PRECISION: i128 = 1074;

pub(super) struct Decimal {
    pub(super) value: i128,
    pub(super) scale: i128,
}

fn denominator() -> Big {
    doubled(small(1), PRECISION)
}

fn step(top: &Big, den: Big) -> (i128, Big) {
    let mut exponent = 0;
    let mut divisor = den;
    let mut limit = doubled(scaled(&divisor, 1, 0), 53);
    while !less(top, &limit) {
        divisor = scaled(&divisor, 2, 0);
        limit = scaled(&limit, 2, 0);
        exponent += 1;
    }
    (exponent, divisor)
}

pub(crate) fn units(num: Big, den: Big) -> Big {
    let top = doubled(num, PRECISION);
    let (exponent, divisor) = step(&top, den);
    doubled(small(nearest(top, &divisor)), exponent)
}

fn same(a: &Big, b: &Big) -> bool {
    !less(a, b) && !less(b, a)
}

fn returns(value: i128, scale: i128, target: &Big) -> bool {
    let rounded = units(tens(small(value), scale), tens(small(1), -scale));
    same(&rounded, target)
}

fn closest(target: &Big, scale: i128) -> i128 {
    let top = tens(scaled(target, 1, 0), -scale);
    nearest(top, &tens(denominator(), scale))
}

fn neighbour(best: i128, target: &Big, scale: i128) -> i128 {
    let product = tens(doubled(small(best), PRECISION), scale);
    let top = tens(scaled(target, 1, 0), -scale);
    if less(&top, &product) {
        best - 1
    } else {
        best + 1
    }
}

fn candidate(target: &Big, scale: i128) -> Option<i128> {
    let best = closest(target, scale);
    if returns(best, scale, target) {
        return Some(best);
    }
    let other = neighbour(best, target, scale);
    if returns(other, scale, target) {
        return Some(other);
    }
    None
}

fn shortest(target: &Big, start: i128) -> Decimal {
    let mut scale = start;
    let mut fuel = 16;
    while fuel > 0 {
        if let Some(value) = candidate(target, scale) {
            return Decimal { value, scale };
        }
        scale -= 1;
        fuel -= 1;
    }
    Decimal {
        value: closest(target, scale),
        scale,
    }
}

fn length(n: &Big) -> i128 {
    let mut limit = small(10);
    let mut count = 1;
    while !less(n, &limit) {
        limit = scaled(&limit, 10, 0);
        count += 1;
    }
    count
}

fn leading(target: &Big) -> i128 {
    let bottom = denominator();
    let guess = length(target) - length(&bottom);
    let top = tens(scaled(target, 1, 0), -guess);
    if less(&top, &tens(bottom, guess)) {
        guess - 1
    } else {
        guess
    }
}

pub(super) enum Rounded {
    Zero,
    Infinite,
    Finite(Decimal),
}

pub(super) fn rounded(num: Big, den: Big) -> Rounded {
    let target = units(num, den);
    if less(&target, &small(1)) {
        return Rounded::Zero;
    }
    if !less(&target, &doubled(small(1), 2098)) {
        return Rounded::Infinite;
    }
    let start = leading(&target);
    Rounded::Finite(shortest(&target, start))
}
