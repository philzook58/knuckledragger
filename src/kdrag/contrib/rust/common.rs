// Scalars and tables. Needs only `core`. A panic means "no answer": what z3 leaves unspecified, or Int overflow.

#[cold]
#[inline(never)]
pub fn trap(why: &str) -> ! {
    panic!("{}", why)
}

const OVERFLOW: &str = "Int overflow";

#[inline(always)]
pub fn add(x: i64, y: i64) -> i64 {
    x.checked_add(y).unwrap_or_else(|| trap(OVERFLOW))
}
#[inline(always)]
pub fn sub(x: i64, y: i64) -> i64 {
    x.checked_sub(y).unwrap_or_else(|| trap(OVERFLOW))
}
#[inline(always)]
pub fn mul(x: i64, y: i64) -> i64 {
    x.checked_mul(y).unwrap_or_else(|| trap(OVERFLOW))
}
#[inline(always)]
pub fn neg(x: i64) -> i64 {
    x.checked_neg().unwrap_or_else(|| trap(OVERFLOW))
}
/// SMT-LIB's `div`: the remainder is never negative.
#[inline(always)]
pub fn div(x: i64, y: i64) -> i64 {
    x.checked_div_euclid(y).unwrap_or_else(|| trap("div by zero or overflow"))
}
#[inline(always)]
pub fn modulo(x: i64, y: i64) -> i64 {
    if y == 0 { trap("mod by zero") }
    x.wrapping_rem_euclid(y)
}
#[inline(always)]
pub fn to_int<T: TryInto<i64>>(x: T) -> i64 {
    x.try_into().unwrap_or_else(|_| trap("BitVec does not fit in i64"))
}
#[inline(always)]
pub fn to_char(x: u32) -> u32 {
    if x > 0x2FFFF { trap("not a Char") }
    x
}

/// A bitvector of `w` bits in the low bits of its container, with zeros above.
/// Results may have junk above `w`: the caller masks.
pub trait Bv: Copy {
    type Signed;
    fn signed(self, w: u32) -> Self::Signed;
    fn udiv(self, y: Self) -> Self;
    fn urem(self, y: Self) -> Self;
    fn sdiv(self, y: Self, w: u32) -> Self;
    fn srem(self, y: Self, w: u32) -> Self;
    fn smod(self, y: Self, w: u32) -> Self;
    fn shl(self, y: Self, w: u32) -> Self;
    fn lshr(self, y: Self, w: u32) -> Self;
    fn ashr(self, y: Self, w: u32) -> Self;
    fn rotl(self, y: Self, w: u32) -> Self;
    fn rotr(self, y: Self, w: u32) -> Self;
}

macro_rules! bv {
    ($u:ty, $i:ty) => {
        impl Bv for $u {
            type Signed = $i;
            #[inline(always)]
            fn signed(self, w: u32) -> $i {
                let up = <$u>::BITS - w;
                ((self << up) as $i) >> up
            }
            #[inline(always)]
            fn udiv(self, y: $u) -> $u {
                self.checked_div(y).unwrap_or(<$u>::MAX)
            }
            #[inline(always)]
            fn urem(self, y: $u) -> $u {
                self.checked_rem(y).unwrap_or(self)
            }
            #[inline(always)]
            fn sdiv(self, y: $u, w: u32) -> $u {
                let (x, y) = (self.signed(w), y.signed(w));
                (if y == 0 { if x < 0 { 1 } else { -1 } } else { x.wrapping_div(y) }) as $u
            }
            #[inline(always)]
            fn srem(self, y: $u, w: u32) -> $u {
                let (x, y) = (self.signed(w), y.signed(w));
                (if y == 0 { x } else { x.wrapping_rem(y) }) as $u
            }
            #[inline(always)]
            fn smod(self, y: $u, w: u32) -> $u {
                let (x, y) = (self.signed(w), y.signed(w));
                if y == 0 { return x as $u }
                let r = x.wrapping_rem(y);
                (if r != 0 && (r < 0) != (y < 0) { r.wrapping_add(y) } else { r }) as $u
            }
            #[inline(always)]
            fn shl(self, y: $u, w: u32) -> $u {
                if y >= w as $u { 0 } else { self << y }
            }
            #[inline(always)]
            fn lshr(self, y: $u, w: u32) -> $u {
                if y >= w as $u { 0 } else { self >> y }
            }
            #[inline(always)]
            fn ashr(self, y: $u, w: u32) -> $u {
                (self.signed(w) >> (if y >= w as $u { w - 1 } else { y as u32 })) as $u
            }
            #[inline(always)]
            fn rotl(self, y: $u, w: u32) -> $u {
                let k = (y % w as $u) as u32;
                if k == 0 { self } else { self << k | self >> (w - k) }
            }
            #[inline(always)]
            fn rotr(self, y: $u, w: u32) -> $u {
                let k = (y % w as $u) as u32;
                if k == 0 { self } else { self >> k | self << (w - k) }
            }
        }
    };
}
bv!(u8, i8);
bv!(u16, i16);
bv!(u32, i32);
bv!(u64, i64);
bv!(u128, i128);

/// Floats, where z3's `=` is not IEEE equality: there is one NaN, and -0 is not +0.
macro_rules! float {
    ($same:ident, $bits:ident, $f:ty, $u:ty) => {
        #[inline(always)]
        pub fn $same(x: $f, y: $f) -> bool {
            x.to_bits() == y.to_bits() || (x.is_nan() && y.is_nan())
        }
        #[inline(always)]
        pub fn $bits(x: $f) -> $u {
            if x.is_nan() { trap("the bits of NaN") }
            x.to_bits()
        }
    };
}
float!(same_f32, bits_f32, f32, u32);
float!(same_f64, bits_f64, f64, u64);

/// What indexes a `Dense` array.
pub trait Key: Copy {
    fn index(self) -> usize;
    fn nth(i: usize) -> Self;
}
macro_rules! key {
    ($($t:ty)*) => { $(impl Key for $t {
        #[inline(always)]
        fn index(self) -> usize { self as usize }
        #[inline(always)]
        fn nth(i: usize) -> $t { i as $t }
    })* };
}
key!(u8 u16 u32);

/// `Store(a, k, v)`. The array comes last so that `k` and `v` may read it before it is moved.
#[inline(always)]
pub fn store<K: Key, V: Clone>(k: K, v: V, mut a: Dense<K, V>) -> Dense<K, V> {
    a.slots()[k.index()] = v;
    a
}
impl<K: Key, V: Copy> Dense<K, V> {
    /// For a host: `data` copied to `at`.
    pub fn fill(mut self, at: usize, data: &[V]) -> Dense<K, V> {
        self.slots()[at..at + data.len()].copy_from_slice(data);
        self
    }
}

/// Little-endian words in a table of bytes. One that wraps around the end is read and written by byte.
macro_rules! word {
    ($load:ident, $store:ident, $u:ty, $n:expr) => {
        impl<K: Key> Dense<K, u8> {
            #[inline(always)]
            pub fn $load(&self, k: K) -> $u {
                let (table, i) = (self.view(), k.index());
                match table.get(i..i + $n) {
                    Some(b) => <$u>::from_le_bytes(b.try_into().unwrap()),
                    None => <$u>::from_le_bytes(core::array::from_fn(|j| table[(i + j) % table.len()])),
                }
            }
        }
        #[inline(always)]
        pub fn $store<K: Key>(k: K, x: $u, mut a: Dense<K, u8>) -> Dense<K, u8> {
            let i = k.index();
            let (table, bytes) = (a.slots(), x.to_le_bytes());
            match table.get_mut(i..i + $n) {
                Some(b) => b.copy_from_slice(&bytes),
                None => {
                    let len = table.len();
                    for j in 0..$n { table[(i + j) % len] = bytes[j] }
                }
            }
            a
        }
    };
}
word!(load2, store2, u16, 2);
word!(load4, store4, u32, 4);
word!(load8, store8, u64, 8);
