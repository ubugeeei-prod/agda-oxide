# Speculative reflection actions

[The speculative interpreter](../../../decisions/2212_speculative_actions.md)
uses a rollback checkpoint shared with `catchTC`.

## Conformance

Agda 2.8.0 with `--no-libraries --double-check` accepted the model
and the nested reflection example in `tc_interpreter.agda`. Ag2O
checked its 36 definitions in reference, cached, native and projection
modes. The native metaprograms, quotation and elaboration suites passed
236 cases. The lint alias passed.

Across all four modes, eight reduced sources agreed with upstream on
acceptance. They cover true and false flags, both nested flag orders,
returning a scalar, catching a speculative failure, discarding a
committed inner action, querying an inferred hole and 200 nested
rollbacks. Six negatives agreed on rejection. They cover a conflicting
committed solution, an unsolved discarded solution, two unhandled
errors, a mistyped unification inside a discarded branch and an invalid
flag. A 21,000-level nested action exited with resource status 3 in
every mode at default limits.

Four upstream positives still produce explicit refusals. They attempt
to return a function or a reflected hole across rollback, create a fresh
name, or leave an unchecked constraint. None count as successes.

## Project probes

Agda 2.8.0 accepted both unmodified project sources with the standard
library and classes pins in the library file and no default libraries.
With the [same pins and include roots](../2026_12_16_inferred_telescopes/README.md),
`Tactic/Case.agda` reaches pending argument obligations at 56:15.
`Tactic/Derive/Show.agda` reaches a suspended list computation at 75:3
that inspects `primQNameToWord64s`. Ag2O cannot observe the upstream
numeric identifiers here, so the returned value remains blocked. These
are still failing roots.

## Shared path cost

[Three ABBA cycles](samples.tsv) compare `df6e5a87` with `245cf1e1`
using reference mode, compact diagnostics and one job. Fresh processes
on an Apple M2 Max with OxCaml 5.4.0+ox produced identical output for
3,000 definitions. Darwin `/usr/bin/time -lp` reported median wall
time of 0.495 s on both builds. Median user time moved from 0.39 to
0.37 s, peak RSS from 45,694,976 to 45,457,408 bytes and retired
instructions from 3.081 to 3.077 billion. The wall ranges were 0.41–0.56
and 0.45–0.60 s on the shared machine.

Each definition uses the pre-existing `catchTC` path to undo a solution.
To reproduce `caught.agda`, write the prefix once and repeat the final
two lines 3,000 times, replacing N in `answerN` with 0 through 2999.
Use LF after every line. SHA-256 is
`466975ab1bbc47a8896412102f7a7221cc661f94c12cfc0c91ef7efa1e36c443`.

```agda
module caught where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Reflection using (bindTC; catchTC; lit; nat; typeError; unify)
open import Agda.Builtin.List using ([])
answerN : Nat
answerN = unquote λ h → catchTC (bindTC (unify h (lit (nat 1))) λ _ → typeError []) (unify h (lit (nat 2)))
```
