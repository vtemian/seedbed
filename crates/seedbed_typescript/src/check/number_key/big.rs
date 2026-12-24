use alloc::vec::Vec;

const BASE: i128 = 0x1000_0000_0000_0000;

pub(super) struct Big {
    limbs: Vec<i128>,
}

#[expect(clippy::vec_init_then_push, reason = "Aeneas does not model vec!")]
pub(super) fn small(value: i128) -> Big {
    let mut limbs = Vec::new();
    limbs.push(value % BASE);
    limbs.push(value / BASE);
    Big { limbs }
}

fn limb(n: &Big, i: usize) -> i128 {
    if i < n.limbs.len() { n.limbs[i] } else { 0 }
}

fn width(a: &Big, b: &Big) -> usize {
    if a.limbs.len() < b.limbs.len() {
        b.limbs.len()
    } else {
        a.limbs.len()
    }
}

pub(super) fn scaled(n: &Big, factor: i128, add: i128) -> Big {
    let mut limbs = Vec::with_capacity(n.limbs.len() + 1);
    let mut carry = add;
    let mut i = 0;
    while i < n.limbs.len() {
        let total = n.limbs[i] * factor + carry;
        limbs.push(total % BASE);
        carry = total / BASE;
        i += 1;
    }
    if carry > 0 {
        limbs.push(carry);
    }
    Big { limbs }
}

pub(super) fn less(a: &Big, b: &Big) -> bool {
    let mut i = width(a, b);
    while i > 0 {
        i -= 1;
        let left = limb(a, i);
        let right = limb(b, i);
        if left != right {
            return left < right;
        }
    }
    false
}

fn minus(a: &Big, b: &Big) -> Big {
    let stop = width(a, b);
    let mut limbs = Vec::with_capacity(stop);
    let mut borrow = 0;
    let mut i = 0;
    while i < stop {
        let left = limb(a, i);
        let right = limb(b, i) + borrow;
        if left < right {
            limbs.push(left + BASE - right);
            borrow = 1;
        } else {
            limbs.push(left - right);
            borrow = 0;
        }
        i += 1;
    }
    Big { limbs }
}

fn raised(n: Big, factor: i128, mut count: i128) -> Big {
    let mut n = n;
    while count > 0 {
        n = scaled(&n, factor, 0);
        count -= 1;
    }
    n
}

pub(super) fn doubled(n: Big, count: i128) -> Big {
    if count <= 0 {
        return n;
    }
    raised(raised(n, 0x800_0000_0000_0000, count / 59), 2, count % 59)
}

pub(super) fn tens(n: Big, count: i128) -> Big {
    if count <= 0 {
        return n;
    }
    raised(raised(n, 1_000_000_000_000_000, count / 15), 10, count % 15)
}

struct Division {
    quotient: i128,
    rest: Big,
}

fn divide(a: Big, b: &Big, bits: usize) -> Division {
    if bits == 0 || less(&a, b) {
        return Division {
            quotient: 0,
            rest: a,
        };
    }
    let half = divide(a, &scaled(b, 2, 0), bits - 1);
    let twice = 2 * half.quotient;
    if less(&half.rest, b) {
        return Division {
            quotient: twice,
            rest: half.rest,
        };
    }
    Division {
        quotient: twice + 1,
        rest: minus(&half.rest, b),
    }
}

pub(super) fn nearest(a: Big, b: &Big) -> i128 {
    let found = divide(a, b, 120);
    let twice = scaled(&found.rest, 2, 0);
    if less(b, &twice) || (!less(&twice, b) && found.quotient % 2 == 1) {
        return found.quotient + 1;
    }
    found.quotient
}
