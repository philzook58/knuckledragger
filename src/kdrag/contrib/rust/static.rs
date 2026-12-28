// No heap at all. An array is memory the host gave, and cannot be cloned: a program that would
// copy one, or that builds a list or a sequence, does not compile.

/// A function from a small bitvector: its table.
pub struct Dense<K: 'static, V: 'static> {
    table: &'static mut [V],
    key: core::marker::PhantomData<K>,
}
impl<K, V> Dense<K, V> {
    /// For a host. The table needs an entry for each `K`.
    pub fn new(table: &'static mut [V]) -> Dense<K, V> {
        Dense { table, key: core::marker::PhantomData }
    }
    #[inline(always)]
    fn slots(&mut self) -> &mut [V] {
        self.table
    }
    /// For a host: the table.
    #[inline(always)]
    pub fn view(&self) -> &[V] {
        self.table
    }
}
impl<K: Key, V: Clone> Dense<K, V> {
    #[inline(always)]
    pub fn select(&self, k: K) -> V {
        self.table[k.index()].clone()
    }
}
