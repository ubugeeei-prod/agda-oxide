# Shadow constructors in bare let bindings

An unqualified `let tm = x in tm` with constructors `tm lvl : K`
and `x : T` failed at the binder on `97b1cf32a`. The release
candidate at `487325c86` checks the seven definitions. Agda 2.8.0
with double checking agrees on all ten probes. These cover bare,
signed, parenthesized and imported names, use of the original
constructor on the right, a record constructor and a constructor
of positive arity. A result of the wrong type, a qualified
constructor from the wrong datatype and a refutable application
are rejected.

The [ABBA controls](controls.tsv) compare those release builds
(`tt355n` and `gt356n`) with one job, reference evaluation,
compact diagnostics, default limits and `OCAMLRUNPARAM=o=25`.
The candidate also includes the intervening sibling field change.
The signed and two rejected controls gave identical outputs and
used 32,768 more bytes of peak RSS each. TypeTopology's `Bases`
checked 789 definitions on both builds. Mean user time went from
2.785 to 2.780 s and peak RSS from 185,516,032 to 184,614,912 bytes.

Lint, 2,509 native cases and 53 HIR comparisons across let and
where, modules and pattern synonyms passed. Agda 2.8.0 double
checked the colocated `ConstructorLet` reduction. No package
addition is counted in this change.
