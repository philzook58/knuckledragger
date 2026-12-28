// Scalars and tables. Needs only `core`. A panic means "no answer": what z3 leaves unspecified, or Int overflow.
use core::ops::*;

#[cold]
#[inline(never)]
pub fn trap(why: &str) -> ! {
    panic!("{}", why)
}

/// `impl Add for T { fn add(self, y: T) -> T { ... } }` for each operator.
macro_rules! ops {
    ($g:tt $t:ty; $($op:ident $f:ident ($x:ident, $y:ident) $e:expr;)*) => { $(op! { $g $t; $op $f ($x, $y) $e })* };
}
macro_rules! op {
    ([$($g:tt)*] $t:ty; $op:ident $f:ident ($x:ident, $y:ident) $e:expr) => {
        impl<$($g)*> $op for $t {
            type Output = $t;
            #[inline(always)]
            fn $f(self, y: $t) -> $t { let ($x, $y) = (self.0, y.0); $e }
        }
    };
}
/// Print and parse as the number inside.
macro_rules! show {
    ([$($g:tt)*] $t:ty, $inner:ty, $new:expr) => {
        impl<$($g)*> core::fmt::Debug for $t {
            fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result { write!(f, "{}", self.0) }
        }
        impl<$($g)*> core::fmt::Display for $t {
            fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result { write!(f, "{}", self.0) }
        }
        impl<$($g)*> core::str::FromStr for $t {
            type Err = <$inner as core::str::FromStr>::Err;
            fn from_str(s: &str) -> Result<$t, Self::Err> { s.parse().map($new) }
        }
    };
}

/// z3's Int, as long as it fits.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Int(pub i64);
#[inline(always)]
fn int(x: Option<i64>) -> Int {
    Int(x.unwrap_or_else(|| trap("Int overflow or division by zero")))
}
ops! { [] Int;
    Add add (x, y) int(x.checked_add(y));
    Sub sub (x, y) int(x.checked_sub(y));
    Mul mul (x, y) int(x.checked_mul(y));
    Div div (x, y) int(x.checked_div_euclid(y)); // SMT-LIB's: the remainder is never negative
    Rem rem (x, y) int(if y == -1 { Some(0) } else { x.checked_rem_euclid(y) });
}
impl Neg for Int {
    type Output = Int;
    #[inline(always)]
    fn neg(self) -> Int { int(self.0.checked_neg()) }
}
impl Int {
    #[inline(always)]
    pub fn bits<R: Bits>(self) -> R { R::of(self.0 as u128) }
}
show!([] Int, i64, Int);

/// Any bitvector.
pub trait Bits: Copy {
    const WIDTH: u32;
    fn wide(self) -> u128;
    /// The low bits of `x`.
    fn of(x: u128) -> Self;
}
#[inline(always)]
pub fn bit<R: Bits>(b: bool) -> R { R::of(b as u128) }

/// `BitVec(W)` in the low bits of a `T`, with zeros above.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct B<T, const W: u32>(T);
pub type U8 = B<u8, 8>;
pub type U16 = B<u16, 16>;
pub type U32 = B<u32, 32>;
pub type U64 = B<u64, 64>;
pub type U128 = B<u128, 128>;
pub type Char = B<u32, 18>;
#[inline(always)]
pub const fn ch(c: char) -> Char { Char::new(c as u32) }

macro_rules! bv { ($($u:ident $i:ident)*) => { $(
    ops! { [const W: u32] B<$u, W>;
        Add add (x, y) Self::new(x.wrapping_add(y));
        Sub sub (x, y) Self::new(x.wrapping_sub(y));
        Mul mul (x, y) Self::new(x.wrapping_mul(y));
        BitAnd bitand (x, y) B(x & y);
        BitOr bitor (x, y) B(x | y);
        BitXor bitxor (x, y) B(x ^ y);
        Div div (x, y) Self::new(x.checked_div(y).unwrap_or($u::MAX));
        Rem rem (x, y) B(x.checked_rem(y).unwrap_or(x));
        Shl shl (x, y) if y >= W as $u { B(0) } else { Self::new(x << y) };
        Shr shr (x, y) if y >= W as $u { B(0) } else { B(x >> y) };
    }
    impl<const W: u32> Not for B<$u, W> {
        type Output = Self;
        #[inline(always)]
        fn not(self) -> Self { Self::new(!self.0) }
    }
    impl<const W: u32> Neg for B<$u, W> {
        type Output = Self;
        #[inline(always)]
        fn neg(self) -> Self { Self::new(self.0.wrapping_neg()) }
    }
    impl<const W: u32> Bits for B<$u, W> {
        const WIDTH: u32 = W;
        #[inline(always)]
        fn wide(self) -> u128 { self.0 as u128 }
        #[inline(always)]
        fn of(x: u128) -> Self { Self::new(x as $u) }
    }
    impl<const W: u32> From<$u> for B<$u, W> {
        #[inline(always)]
        fn from(x: $u) -> Self { Self::new(x) }
    }
    impl<const W: u32> B<$u, W> {
        #[inline(always)]
        pub const fn new(x: $u) -> Self { B(x & ($u::MAX >> ($u::BITS - W))) }
        #[inline(always)]
        pub const fn get(self) -> $u { self.0 }
        #[inline(always)]
        pub fn signed(self) -> $i { ((self.0 << ($u::BITS - W)) as $i) >> ($u::BITS - W) }
        #[inline(always)]
        pub fn sdiv(self, y: Self) -> Self {
            let (x, y) = (self.signed(), y.signed());
            Self::new((if y == 0 { if x < 0 { 1 } else { -1 } } else { x.wrapping_div(y) }) as $u)
        }
        #[inline(always)]
        pub fn srem(self, y: Self) -> Self {
            let (x, y) = (self.signed(), y.signed());
            Self::new((if y == 0 { x } else { x.wrapping_rem(y) }) as $u)
        }
        #[inline(always)]
        pub fn smod(self, y: Self) -> Self {
            let r = self.srem(y);
            if r.0 != 0 && y.0 != 0 && (r.signed() < 0) != (y.signed() < 0) { r + y } else { r }
        }
        #[inline(always)]
        pub fn ashr(self, y: Self) -> Self {
            Self::new((self.signed() >> (if y.0 >= W as $u { W - 1 } else { y.0 as u32 })) as $u)
        }
        #[inline(always)]
        pub fn rotl(self, y: Self) -> Self {
            let k = y.0 % W as $u;
            (self << B(k)) | (self >> B(W as $u - k))
        }
        #[inline(always)]
        pub fn rotr(self, y: Self) -> Self {
            let k = y.0 % W as $u;
            (self >> B(k)) | (self << B(W as $u - k))
        }
        #[inline(always)]
        pub fn concat<R: Bits>(self, y: impl Bits) -> R { concat(self, y) }
        #[inline(always)]
        pub fn extract<R: Bits>(self, low: u32) -> R { R::of((self.0 >> low) as u128) }
        #[inline(always)]
        pub fn zext<R: Bits>(self) -> R { R::of(self.0 as u128) }
        #[inline(always)]
        pub fn sext<R: Bits>(self) -> R { R::of(self.signed() as u128) }
        #[inline(always)]
        pub fn to_int(self) -> Int { int(self.0.try_into().ok()) }
        #[inline(always)]
        pub fn to_sint(self) -> Int { int(self.signed().try_into().ok()) }
        #[inline(always)]
        pub fn to_char(self) -> Char {
            if self.0 as u128 > 0x2FFFF { trap("not a Char") }
            Char::new(self.0 as u32)
        }
    }
    show!([const W: u32] B<$u, W>, $u, Self::new);
)* }; }
bv!(u8 i8 u16 i16 u32 i32 u64 i64 u128 i128);
#[inline(always)]
fn concat<X: Bits, Y: Bits, R: Bits>(x: X, y: Y) -> R { R::of(x.wide() << Y::WIDTH | y.wide()) }

/// Floats. `==` is z3's: there is one NaN, and -0 is not +0. IEEE equality is `feq`.
macro_rules! float { ($($t:ident $f:ident $u:ident)*) => { $(
    #[derive(Clone, Copy, PartialOrd, Default)]
    pub struct $t(pub $f);
    ops! { [] $t; Add add (x, y) $t(x + y); Sub sub (x, y) $t(x - y); Mul mul (x, y) $t(x * y); Div div (x, y) $t(x / y); }
    impl Neg for $t {
        type Output = $t;
        #[inline(always)]
        fn neg(self) -> $t { $t(-self.0) }
    }
    impl PartialEq for $t {
        #[inline(always)]
        fn eq(&self, y: &$t) -> bool { self.0.to_bits() == y.0.to_bits() || (self.0.is_nan() && y.0.is_nan()) }
    }
    impl Eq for $t {}
    impl core::hash::Hash for $t {
        fn hash<H: core::hash::Hasher>(&self, h: &mut H) {
            (if self.0.is_nan() { 0 } else { self.0.to_bits() }).hash(h)
        }
    }
    impl $t {
        #[inline(always)]
        pub fn feq(self, y: $t) -> bool { self.0 == y.0 }
        pub fn min(self, y: $t) -> $t { $t(self.ordered(y).min(y.0)) }
        pub fn max(self, y: $t) -> $t { $t(self.ordered(y).max(y.0)) }
        fn ordered(self, y: $t) -> $f {
            if self.0 == 0.0 && y.0 == 0.0 && self != y { trap("the order of +0 and -0") }
            self.0
        }
        #[inline(always)]
        pub fn negative(self) -> bool { !self.0.is_nan() && self.0.is_sign_negative() }
        #[inline(always)]
        pub fn positive(self) -> bool { !self.0.is_nan() && self.0.is_sign_positive() }
        #[inline(always)]
        pub fn of_bits(x: impl Bits) -> $t { $t($f::from_bits(x.wide() as $u)) }
        #[inline(always)]
        pub fn to_bits<R: Bits>(self) -> R {
            if self.0.is_nan() { trap("the bits of NaN") }
            R::of(self.0.to_bits() as u128)
        }
    }
    show!([] $t, $f, $t);
)* }; }
float!(F32 f32 u32 F64 f64 u64);

/// `Store(a, k, v)`. The array comes last so that `k` and `v` may read it before it is moved.
#[inline(always)]
pub fn store<A: Array>(k: A::Key, v: A::Value, a: A) -> A { a.set(k, v) }
pub trait Array {
    type Key;
    type Value;
    fn set(self, k: Self::Key, v: Self::Value) -> Self;
}
impl<K: Bits, V: Clone> Array for Dense<K, V> {
    type Key = K;
    type Value = V;
    #[inline(always)]
    fn set(mut self, k: K, v: V) -> Self {
        self.slots()[k.wide() as usize] = v;
        self
    }
}
impl<K: Bits, V: Clone> Dense<K, V> {
    #[inline(always)]
    pub fn select(&self, k: K) -> V { self.view()[k.wide() as usize].clone() }
    /// For a host: `data` copied to `at`.
    pub fn fill<T: Clone + Into<V>>(mut self, at: usize, data: &[T]) -> Self {
        self.slots()[at..at + data.len()].iter_mut().zip(data).for_each(|(v, x)| *v = x.clone().into());
        self
    }
}

pub fn distinct<T: PartialEq>(xs: &[T]) -> bool {
    xs.iter().enumerate().all(|(i, x)| !xs[..i].contains(x))
}

/// The fields of a constructor, looked at.
macro_rules! get { ($c:path, $x:expr) => { match &$x { $c(fields) => &**fields, _ => trap("wrong constructor") } }; }
/// The fields of a constructor, moved out.
macro_rules! open { ($c:path, $x:expr) => { match $x { $c(fields) => fields.take(), _ => trap("wrong constructor") } }; }
pub(crate) use {get, open};

/// The fields of a constructor that is not recursive.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct In<T>(T);
impl<T> In<T> {
    #[inline(always)]
    pub fn new(x: T) -> In<T> { In(x) }
    #[inline(always)]
    pub fn take(self) -> T { self.0 }
}
impl<T> Deref for In<T> {
    type Target = T;
    #[inline(always)]
    fn deref(&self) -> &T { &self.0 }
}
