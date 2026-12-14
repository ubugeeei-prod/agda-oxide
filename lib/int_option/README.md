# Reserved-value integers

`Int_option.value` preserves every native integer except `max_int`.
`Int_option.t` uses that value to represent absence in one immediate word.
Use `of_int` to wrap an integer, which makes `max_int` absent and every other
value present; `get` to obtain a present value, raising `Invalid_argument` when
absent; and `matches` to look up that identity in optional storage.

The incremental engine reserves the maximum identity at allocation time and
stores optional identities in its fixed membership window. Both types retain
the native integer representation. The compiler checks the allocation
contracts. The Agda model proves that encoding and decoding a bounded
identity or the reserved maximum round-trips, that `of_int` loses no
integer, that a present value is never the maximum, that `is_none` holds
exactly for the maximum, that `get` returns a present integer unchanged and
refuses the absent one, and that a match identifies the stored entry.
