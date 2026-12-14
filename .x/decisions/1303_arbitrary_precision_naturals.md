# Check natural literals and arithmetic beyond 128 bits

Agda's natural numbers are unbounded. [Decision 0768](0768_bounded_naturals.md)
widened arithmetic to 128 bits and exhausted the literal budget beyond.
`Cubical.Data.Nat.Root` at
[f92da774](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Data/Nat/Root.agda#L138)
squares 41-digit numbers, and the [self-hosting inventory](1294_self_hosting_inventory.md)
lists constants of 2¹²⁸ and more as the first gap that specifications
work around.

Keep tagged integers for values up to `max_int` and replace the 128-bit
fallback with [`Natural`](../../lib/natural/README.md), a
language-independent library with the same interface. Its canonical
variable-length encoding keeps structural equality, hashing and import
snapshots exact. Bound values by 4,096 bytes. Schoolbook multiplication
and division of two maximal values then cost about 16 million byte
operations, and every result beyond the bound still raises
`Resource_exhausted Literal`, reported as "literal is outside the
supported range". Conversions to `Word64` read the low 64 bits as before.

The kernel only changes the module behind `Term.Wide`. Literal tests now
accept values past 2¹²⁸, reject 2³²⁷⁶⁸, and expect a wrapped claim such as
`2¹²⁸ - 1 + 1 ≡ 0` to fail as a type mismatch rather than a resource
error. The owned `natural_limit` fixture uses 2³²⁷⁶⁸.

## Open questions

`Cubical.Data.Nat.Root` now stops on "checking resource budget exhausted"
after 2.3 s at any step budget, so a depth or stack limit is reached
first. Its search returns a dependent pair whose proof component Agda
never evaluates. Whether eager argument evaluation explains it is being
measured with the call-by-need prototype.
