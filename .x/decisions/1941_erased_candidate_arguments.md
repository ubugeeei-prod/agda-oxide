# Check erased parameters of selected instances at compile time

In `Scope.Core`, the omitted instance field of `iLawfulMonoidScope`
selects a candidate with an erased hidden `name` argument. The solver
finds the right value, then applies a run-time quantity check to the
implicit argument. The error appears at the first `rightIdentity`
copattern as an uninferred implicit argument.

When committing a candidate, create an ordinary typed metavariable for
an erased binder in compile-time mode. A relevant binder uses the
current mode, and an instance binder still delegates to instance search.

The regression case accepts an inferred erased `Nat` parameter and
rejects the corresponding relevant parameter. Pinned Agda 2.8.0 with
`--double-check` agrees on both inputs and accepts the reduced copattern.
Its ordinary check accepts the original `Scope.Core` and `Scope.Reverse`.
The extra double check fails earlier in the pinned Haskell semigroup
import with `HidingMismatch`.

All four Ag2O modes check the original Core and Reverse modules with 53
and 18 definitions, respectively. The direct Scope inventory reaches
six of 14 modules; the other eight first stop at `Split.agda:83:34`.
The 94 instance cases, formatting, lint, and 666-line audit passed.

Eight alternating check pairs on the pinned `Haskell/Law/Monoid/List.agda`
produced byte-identical output for seven definitions. Median process CPU
time on Darwin arm64 was 96.9 ms before and 96.1 ms after. The baseline
was the combined erasure fixes at `a66b4b09c`.
