// Heap values, reference counted. Everything is immutable from outside, and an operation that
// takes its argument by value writes in place when that was the only reference.

use alloc::rc::Rc;
use alloc::vec::Vec;
use core::hash::{Hash, Hasher};

/// The fields of a recursive constructor.
pub struct P<T: 'static>(Option<Rc<T>>);

impl<T> P<T> {
    #[inline(always)]
    pub fn new(x: T) -> P<T> {
        P(Some(Rc::new(x)))
    }
    /// The fields: moved out if this was the only reference, else copied.
    #[inline(always)]
    pub fn take(mut self) -> T
    where
        T: Clone,
    {
        match self.0.take() {
            Some(rc) => Rc::try_unwrap(rc).unwrap_or_else(|rc| (*rc).clone()),
            None => unreachable!(),
        }
    }
}
impl<T> Clone for P<T> {
    #[inline(always)]
    fn clone(&self) -> P<T> {
        P(self.0.clone())
    }
}
impl<T> Deref for P<T> {
    type Target = T;
    #[inline(always)]
    fn deref(&self) -> &T {
        match &self.0 {
            Some(rc) => rc,
            None => unreachable!(),
        }
    }
}
impl<T: PartialEq> PartialEq for P<T> {
    fn eq(&self, other: &P<T>) -> bool {
        match (&self.0, &other.0) {
            (Some(x), Some(y)) => Rc::ptr_eq(x, y) || **x == **y,
            _ => unreachable!(),
        }
    }
}
impl<T: Eq> Eq for P<T> {}
impl<T: Hash> Hash for P<T> {
    fn hash<H: Hasher>(&self, h: &mut H) {
        (**self).hash(h)
    }
}
impl<T: core::fmt::Debug> core::fmt::Debug for P<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        (**self).fmt(f)
    }
}

/// Freeing a long list must not recurse once per element: past some depth, what is to be
/// freed waits in a queue for the outermost call.
impl<T> Drop for P<T> {
    #[inline(always)]
    fn drop(&mut self) {
        if let Some(rc) = self.0.take() {
            if Rc::strong_count(&rc) == 1 {
                free(rc)
            }
        }
    }
}
#[inline(never)]
fn free<T: 'static>(rc: Rc<T>) {
    let depth = heap::DEPTH.get();
    if depth >= 200 {
        heap::later(rc);
        return;
    }
    heap::DEPTH.set(depth + 1);
    drop(rc);
    heap::DEPTH.set(depth);
    if depth == 0 {
        while let Some(rc) = heap::next() {
            heap::DEPTH.set(1);
            drop(rc);
            heap::DEPTH.set(0);
        }
    }
}
#[cfg(feature_std)]
mod heap {
    use super::*;
    use core::any::Any;
    use core::cell::{Cell, RefCell};
    std::thread_local! {
        pub static DEPTH: Cell<u32> = const { Cell::new(0) };
        static QUEUE: RefCell<Vec<Rc<dyn Any>>> = const { RefCell::new(Vec::new()) };
    }
    pub fn later<T: 'static>(rc: Rc<T>) {
        QUEUE.with(|q| q.borrow_mut().push(rc))
    }
    pub fn next() -> Option<Rc<dyn Any>> {
        QUEUE.with(|q| q.borrow_mut().pop())
    }
}
/// Without threads there is no safe global: free recursively.
#[cfg(not(feature_std))]
mod heap {
    use super::*;
    pub struct Depth;
    pub static DEPTH: Depth = Depth;
    impl Depth {
        pub fn get(&self) -> u32 { 1 }
        pub fn set(&self, _: u32) {}
    }
    pub fn later<T: 'static>(_: Rc<T>) {}
    pub fn next() -> Option<Rc<()>> { None }
}

/// A slice of a shared buffer.
pub struct Seq<T> {
    buf: Rc<Vec<T>>,
    start: usize,
    end: usize,
}
impl<T> Clone for Seq<T> {
    #[inline(always)]
    fn clone(&self) -> Seq<T> {
        Seq { buf: self.buf.clone(), start: self.start, end: self.end }
    }
}
impl<T> Deref for Seq<T> {
    type Target = [T];
    #[inline(always)]
    fn deref(&self) -> &[T] {
        &self.buf[self.start..self.end]
    }
}
impl<T: PartialEq> PartialEq for Seq<T> {
    fn eq(&self, other: &Seq<T>) -> bool {
        **self == **other
    }
}
impl<T: Eq> Eq for Seq<T> {}
impl<T: Hash> Hash for Seq<T> {
    fn hash<H: Hasher>(&self, h: &mut H) {
        (**self).hash(h)
    }
}
impl<T: core::fmt::Debug> core::fmt::Debug for Seq<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        (**self).fmt(f)
    }
}
impl<T: Clone> From<Vec<T>> for Seq<T> {
    fn from(v: Vec<T>) -> Seq<T> {
        let end = v.len();
        Seq { buf: Rc::new(v), start: 0, end }
    }
}
impl<T: Clone> Seq<T> {
    #[inline(always)]
    pub fn length(&self) -> Int {
        Int((self.end - self.start) as i64)
    }
    #[inline(always)]
    pub fn nth(&self, i: Int) -> &T {
        match usize::try_from(i.0).ok().and_then(|i| self.get(i)) {
            Some(x) => x,
            None => trap("index out of range"),
        }
    }
    #[inline(always)]
    pub fn at(&self, i: Int) -> T {
        self.nth(i).clone()
    }
    /// The buffer if nothing else can see it, ready to push to, else a copy with room to grow.
    #[inline(always)]
    fn own(mut self, extra: usize) -> Seq<T> {
        match Rc::get_mut(&mut self.buf) {
            Some(v) => v.truncate(self.end),
            None => {
                let mut v = Vec::with_capacity((2 * self.len()).max(self.len() + extra).max(4));
                v.extend_from_slice(&self);
                self = v.into();
            }
        }
        self
    }
    #[inline(always)]
    pub fn push(self, x: T) -> Seq<T> {
        let mut s = self.own(1);
        if let Some(v) = Rc::get_mut(&mut s.buf) {
            v.push(x);
        }
        s.end += 1;
        s
    }
    pub fn concat(self, other: &Seq<T>) -> Seq<T> {
        if self.is_empty() { return other.clone() }
        if other.is_empty() { return self }
        let mut s = self.own(other.len());
        if let Some(v) = Rc::get_mut(&mut s.buf) {
            v.extend_from_slice(other);
        }
        s.end += other.len();
        s
    }
    /// z3's `seq.extract`: empty unless `0 <= i < |s|` and `0 < n`.
    #[inline(always)]
    pub fn extract(&self, i: Int, n: Int) -> Seq<T> {
        let (i, n, len) = (i.0, n.0, self.length().0);
        let (from, to) = if i < 0 || i >= len || n <= 0 { (0, 0) } else { (i, i + n.min(len - i)) };
        Seq { end: self.start + to as usize, start: self.start + from as usize, buf: self.buf.clone() }
    }
    pub fn map<U: Clone>(&self, f: impl Fn(T) -> U) -> Seq<U> {
        self.iter().cloned().map(f).collect::<Vec<U>>().into()
    }
    pub fn mapi<U: Clone>(&self, start: Int, f: impl Fn(Int, T) -> U) -> Seq<U> {
        let index = |k| start + Int(k as i64);
        self.iter().cloned().enumerate().map(|(k, x)| f(index(k), x)).collect::<Vec<U>>().into()
    }
    pub fn foldl<A>(&self, init: A, f: impl Fn(A, T) -> A) -> A {
        self.iter().cloned().fold(init, f)
    }
    pub fn contains_seq(&self, part: &Seq<T>) -> bool
    where
        T: PartialEq,
    {
        part.is_empty() || self.windows(part.len()).any(|w| *w == **part)
    }
}
/// A String literal.
pub fn text(s: &str) -> Seq<Char> {
    s.chars().map(|c| Char::new(c as u32)).collect::<Vec<Char>>().into()
}

/// A function from a small bitvector: its table.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Dense<K, V> {
    table: Rc<Vec<V>>,
    key: core::marker::PhantomData<K>,
}
impl<K, V> core::fmt::Debug for Dense<K, V> {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        f.write_str("Dense")
    }
}
impl<K: Bits, V: Clone> Dense<K, V> {
    pub fn k(v: V) -> Dense<K, V> {
        vec![v; 1 << K::WIDTH].into()
    }
    pub fn lambda(f: impl Fn(K) -> V) -> Dense<K, V> {
        (0..1u128 << K::WIDTH).map(|i| f(K::of(i))).collect::<Vec<V>>().into()
    }
}
impl<K, V> From<Vec<V>> for Dense<K, V> {
    fn from(v: Vec<V>) -> Dense<K, V> {
        Dense { table: Rc::new(v), key: core::marker::PhantomData }
    }
}
impl<K, V: Clone> Dense<K, V> {
    /// The table, copied first if something else can see it.
    #[inline(always)]
    fn slots(&mut self) -> &mut [V] {
        Rc::make_mut(&mut self.table).as_mut_slice()
    }
    /// For a host: the table.
    #[inline(always)]
    pub fn view(&self) -> &[V] {
        &self.table
    }
}

#[cfg(feature_std)]
type Table<K, V> = std::collections::HashMap<K, V, core::hash::BuildHasherDefault<Fx>>;
#[cfg(feature_std)]
pub trait Index: Clone + Eq + Hash {}
#[cfg(feature_std)]
impl<K: Clone + Eq + Hash> Index for K {}

/// rustc's hash function.
#[derive(Default)]
pub struct Fx(u64);
impl Hasher for Fx {
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes { self.write_u64(*b as u64) }
    }
    #[inline(always)]
    fn write_u64(&mut self, x: u64) {
        self.0 = self.0.wrapping_add(x).wrapping_mul(0xf1357aea2e62a9c5);
    }
    #[inline(always)]
    fn write_u32(&mut self, x: u32) { self.write_u64(x as u64) }
    #[inline(always)]
    fn write_u16(&mut self, x: u16) { self.write_u64(x as u64) }
    #[inline(always)]
    fn write_u8(&mut self, x: u8) { self.write_u64(x as u64) }
    #[inline(always)]
    fn write_i64(&mut self, x: i64) { self.write_u64(x as u64) }
    #[inline(always)]
    fn write_isize(&mut self, x: isize) { self.write_u64(x as u64) }
    #[inline(always)]
    fn write_usize(&mut self, x: usize) { self.write_u64(x as u64) }
}

/// Any other function: a constant or a closure, and what was stored over it.
#[cfg(feature_std)]
pub struct Map<K, V> {
    base: Base<K, V>,
    table: Rc<Table<K, V>>,
}
#[cfg(feature_std)]
enum Base<K, V> {
    Constant(V),
    Closure(Rc<dyn Fn(K) -> V>),
}
#[cfg(feature_std)]
impl<K, V: Clone> Clone for Map<K, V> {
    fn clone(&self) -> Map<K, V> {
        let base = match &self.base {
            Base::Constant(v) => Base::Constant(v.clone()),
            Base::Closure(f) => Base::Closure(f.clone()),
        };
        Map { base, table: self.table.clone() }
    }
}
#[cfg(feature_std)]
impl<K: Index, V: Clone> Map<K, V> {
    pub fn k(v: V) -> Map<K, V> {
        Map { base: Base::Constant(v), table: Rc::default() }
    }
    pub fn lambda(f: impl Fn(K) -> V + 'static) -> Map<K, V> {
        Map { base: Base::Closure(Rc::new(f)), table: Rc::default() }
    }
    #[inline(always)]
    pub fn select(&self, k: K) -> V {
        if !self.table.is_empty() {
            if let Some(v) = self.table.get(&k) { return v.clone() }
        }
        match &self.base {
            Base::Constant(v) => v.clone(),
            Base::Closure(f) => f(k),
        }
    }
}
#[cfg(feature_std)]
impl<K: Index, V: Clone> Array for Map<K, V> {
    type Key = K;
    type Value = V;
    #[inline(always)]
    fn set(mut self, k: K, v: V) -> Self {
        Rc::make_mut(&mut self.table).insert(k, v);
        self
    }
}
/// Equal if visibly so. Anything else is "no answer": closures cannot be compared.
#[cfg(feature_std)]
impl<K: Index, V: PartialEq + Clone> PartialEq for Map<K, V> {
    fn eq(&self, other: &Map<K, V>) -> bool {
        let (same_base, constants) = match (&self.base, &other.base) {
            (Base::Constant(x), Base::Constant(y)) => (x == y, true),
            (Base::Closure(f), Base::Closure(g)) => (Rc::ptr_eq(f, g), false),
            _ => (false, false),
        };
        if same_base && Rc::ptr_eq(&self.table, &other.table) { return true }
        let agree = |a: &Self, b: &Self| a.table.iter().all(|(k, v)| b.select(k.clone()) == *v);
        if (same_base || constants) && !(agree(self, other) && agree(other, self)) { return false }
        if same_base { return true }
        trap("equality of functions")
    }
}
#[cfg(feature_std)]
impl<K: Index, V: Eq + Clone> Eq for Map<K, V> {}
#[cfg(feature_std)]
impl<K, V> Hash for Map<K, V> {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}
#[cfg(feature_std)]
impl<K, V> core::fmt::Debug for Map<K, V> {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        f.write_str("Map")
    }
}
