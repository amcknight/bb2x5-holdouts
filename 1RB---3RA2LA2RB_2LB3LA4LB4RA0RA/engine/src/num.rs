//! Whole numbers kept as their remainder by 3^DIGITS, in limbs of twenty base-3 digits.
//!
//! In base 3 the remainder by a power of 3 is the low digits, so adding, doubling and multiplying need no
//! division: what does not fit falls off the top. Dividing by a power of 3 takes digits off the bottom, and
//! the same number of digits at the top then say nothing; the caller counts those.
//!
//! How many limbs are worked on can be lowered as the run goes (`hold`): every number is then its remainder by
//! the smaller power of 3, at no cost, and all the work is less. It is never raised again.

use std::cell::Cell;

pub const LIMBS: usize = 20;
pub const LIMB_DIGITS: u32 = 20;
pub const DIGITS: u32 = LIMB_DIGITS * LIMBS as u32;
const HALF: u64 = 0xFFFF_FFFF;
const BASE: u64 = 3_486_784_401; // 3^20, below 2^32, so a product of two limbs fits in 64 bits

thread_local! {
    static HELD: Cell<usize> = const { Cell::new(LIMBS) };
}

#[inline]
fn held() -> usize {
    HELD.with(Cell::get)
}

/// From now on hold `digits` digits, to the next whole limb, if that is fewer than now. The digits held.
pub fn hold(digits: u32) -> u32 {
    let limbs = (digits.div_ceil(LIMB_DIGITS) as usize).clamp(4, held());
    HELD.with(|h| h.set(limbs));
    limbs as u32 * LIMB_DIGITS
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Num([u64; LIMBS]);

pub fn pow3(n: u32) -> u64 {
    3u64.pow(n)
}

impl Num {
    pub const ZERO: Num = Num([0; LIMBS]);

    pub fn small(mut v: u64) -> Num {
        let mut out = Num::ZERO;
        for limb in out.0.iter_mut().take(3) {
            *limb = v % BASE;
            v /= BASE;
        }
        out
    }

    pub fn is_zero(&self) -> bool {
        self.0[..held()].iter().all(|&l| l == 0)
    }

    pub fn add(&mut self, other: &Num) {
        let mut over = 0;
        for (a, b) in self.0[..held()].iter_mut().zip(other.0) {
            let v = *a + b + over;
            (*a, over) = if v >= BASE { (v - BASE, 1) } else { (v, 0) };
        }
    }

    /// Add a number below 2^63.
    pub fn add_small(&mut self, v: u64) {
        let mut over = v;
        for limb in &mut self.0[..held()] {
            if over == 0 {
                return;
            }
            let sum = *limb + over;
            *limb = sum % BASE;
            over = sum / BASE;
        }
    }

    pub fn sub(&mut self, other: &Num) {
        let mut borrow = 0;
        for (a, b) in self.0[..held()].iter_mut().zip(other.0) {
            let take = b + borrow;
            borrow = u64::from(*a < take);
            *a = *a + borrow * BASE - take;
        }
    }

    /// Times a number below 2^32.
    pub fn times(&mut self, m: u64) {
        let mut over = 0;
        for limb in &mut self.0[..held()] {
            let v = *limb * m + over;
            *limb = v % BASE;
            over = v / BASE;
        }
    }

    pub fn times_two_to(&mut self, mut e: u64) {
        while e > 0 {
            let step = e.min(31);
            self.times(1 << step);
            e -= step;
        }
    }

    pub fn times_pow3(&mut self, mut n: u32) {
        while n > 0 {
            let step = n.min(LIMB_DIGITS);
            self.times(pow3(step));
            n -= step;
        }
    }

    pub fn product(&self, other: &Num) -> Num {
        let (n, mut out) = (held(), Num::ZERO);
        // A limb of the answer is a sum of up to LIMBS products of two limbs, each below 2^64 but the sum not.
        // So the low and the high halves of the products are summed apart, and the sum is `low + high * 2^32`.
        let (mut low, mut high) = (0u64, 0u64);
        for k in 0..n {
            for (a, b) in self.0[..=k].iter().zip(other.0[..=k].iter().rev()) {
                let p = a * b;
                low += p & HALF;
                high += p >> 32;
            }
            // (BASE - 1) * 2^32 + low is below 2^64: BASE * 2^32 is 1.5e19, and low is below LIMBS * 2^33
            let v = ((high % BASE) << 32) + low;
            out.0[k] = v % BASE;
            (low, high) = (((high / BASE) << 32) + v / BASE, 0); // what goes over to the next limb
        }
        out
    }

    /// Divide by 3^n, n at most 20, and give the remainder. One and two digits are most of the work, and with
    /// the divisor written out the compiler divides by multiplying.
    fn cut_limb(&mut self, n: u32) -> u64 {
        match n {
            1 => self.cut_by(3, BASE / 3),
            2 => self.cut_by(9, BASE / 9),
            _ => self.cut_by(pow3(n), pow3(LIMB_DIGITS - n)),
        }
    }

    #[inline(always)]
    fn cut_by(&mut self, p: u64, up: u64) -> u64 {
        let (n, rest) = (held(), self.0[0] % p);
        for i in 0..n {
            let next = if i + 1 < n { self.0[i + 1] % p } else { 0 };
            self.0[i] = self.0[i] / p + next * up;
        }
        rest
    }

    /// Divide by 3^n, n at most 40, and give the remainder.
    pub fn cut(&mut self, n: u32) -> u64 {
        let first = n.min(LIMB_DIGITS);
        let low = self.cut_limb(first);
        if n == first {
            return low;
        }
        low + self.cut_limb(n - first) * pow3(first)
    }

    pub fn last_digit(&self) -> u8 {
        (self.0[0] % 3) as u8
    }

    /// Keep the low `digits` digits.
    pub fn keep(&mut self, digits: u32) {
        let (whole, part) = ((digits / LIMB_DIGITS) as usize, digits % LIMB_DIGITS);
        for (i, limb) in self.0[..held()].iter_mut().enumerate().skip(whole) {
            *limb = if i == whole { *limb % pow3(part) } else { 0 };
        }
    }

    /// The low `n` digits, most significant first.
    pub fn digits(&self, n: u32) -> String {
        let mut left = *self;
        let mut out: Vec<u8> = (0..n).map(|_| b'0' + left.cut(1) as u8).collect();
        out.reverse();
        String::from_utf8(out).unwrap_or_default()
    }

    pub fn from_digits(text: &str) -> Num {
        let mut out = Num::ZERO;
        for c in text.bytes() {
            out.times(3);
            out.add(&Num::small(u64::from(c - b'0')));
        }
        out
    }

    /// 2^e, by squaring.
    pub fn two_to(e: u64) -> Num {
        let mut out = Num::small(1);
        for bit in (0..64 - e.leading_zeros()).rev() {
            out = out.product(&out);
            if e >> bit & 1 == 1 {
                out.times(2);
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn big(text: &str) -> Num {
        Num::from_digits(text)
    }

    #[test]
    fn fewer_limbs_held_is_the_remainder() {
        let (a, b) = (Num::two_to(5000), Num::two_to(777));
        let mut whole = a.product(&b);
        whole.add(&a);
        whole.sub(&b);
        let last = whole.digits(100);
        assert_eq!(hold(105), 120);
        let mut fewer = a.product(&b);
        fewer.add(&a);
        fewer.sub(&b);
        assert_eq!((fewer.digits(100), Num::two_to(5777).digits(120)), (last, a.product(&b).digits(120)));
        assert_eq!(hold(400), 120, "and it is not raised again");
    }

    #[test]
    fn digits_go_in_and_come_out() {
        let text = "2101220010221012210020112210";
        assert_eq!(big(text).digits(text.len() as u32), text);
        assert_eq!(Num::small(3u64.pow(25) + 5).digits(27), "010000000000000000000000012");
    }

    #[test]
    fn adding_and_taking_away() {
        let (a, b) = (big("2222222222222222222222222"), big("1"));
        let mut sum = a;
        sum.add(&b);
        assert_eq!(sum.digits(26), "10000000000000000000000000");
        sum.sub(&b);
        assert_eq!(sum, a);
        let mut below = Num::ZERO; // 0 - 1 is the largest number there is
        below.sub(&b);
        assert_eq!(below.digits(DIGITS), "2".repeat(DIGITS as usize));
    }

    #[test]
    fn products_agree_with_repeated_doubling() {
        let mut doubled = Num::small(1);
        for e in 0..2000u64 {
            assert_eq!(Num::two_to(e), doubled, "2^{e}");
            doubled.times(2);
        }
        let (mut a, b) = (Num::two_to(700), Num::two_to(1234));
        assert_eq!(a.product(&b), Num::two_to(1934));
        a.times_two_to(1234);
        assert_eq!(a, Num::two_to(1934));
    }

    #[test]
    fn cutting_takes_digits_off_the_bottom() {
        let text = "210122001022101221002011221021012200102210122100201122102";
        for n in 0..=40u32 {
            let mut x = big(text);
            let rest = x.cut(n);
            let at = text.len() - n as usize;
            assert_eq!(x.digits(at as u32), &text[..at], "cut by {n}");
            assert_eq!(Num::small(rest).digits(n), &text[at..]);
        }
        let mut x = big(text);
        x.keep(23);
        assert_eq!(x.digits(30), format!("0000000{}", &text[text.len() - 23..]));
        x.times_pow3(27);
        assert_eq!(x.digits(50), format!("{}{}", &text[text.len() - 23..], "0".repeat(27)));
    }
}
