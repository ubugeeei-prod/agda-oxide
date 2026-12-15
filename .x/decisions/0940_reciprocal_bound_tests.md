# Test when applied level bounds imply equality

The [applied level rule](0937_applied_level_bounds.md) needs the same two
applications in both bounds. Two examples in the [native tests](../../agda-oxide/semantics/core/unify/unify_test.ml)
show why checking only part of the equation would lose valid solutions.

- The constant function `a x = lzero` and the identity `b x = x` satisfy
  `a lzero ⊔ b lzero ≡ a lzero` and `a x ⊔ b x ≡ b x`. They differ at
  `lsuc lzero`. Changing the argument prevents the bounds from meeting.
- A chain `c ≤ a ≤ b` has a solution with `c = a = lzero` and
  `b = lsuc lzero`. Reversing the operands of the second maximum still
  permits that solution.

Both cases leave the equations open, then supply the witnesses and retry
to completion. Agda 2.8.0 with `--safe --double-check` checked the existing
[model](../../agda-oxide/semantics/core/unify/unify.agda) and local proofs of
these bounds. It rejected equality of the two functions at `lsuc lzero`
with `UnequalLevel`.

The other cases exercise the shortcut itself. A repeated variable must
be declined before assignment can mask the mistake. A reciprocal
equation at position 32 permits a successful probe, while position 33
waits. Neither probe may change the queue or commit a solution.
Alignment, comparison against the single operand and scanning guarded
equations must all consume steps. Exhaustion leaves the state unsolved.

## Focused mutation evidence

At `8afeb129`, number sites with `Mutate.sites ~first:1` on `unify.ml`.
Select lines 1979–2063 (`absorb_level_maximum`) and use
`Mutate.instrument` and `Mirror.build` on `unify_test.exe` with two Dune
jobs. Run each suite with `AGX_MUTANT` unset and then once per site,
with a five-second limit. Both controls passed. No sites were excluded
and no run timed out.

| Region | Sites | Detected before | Detected after |
| --- | ---: | ---: | ---: |
| Applied metavariables, lines 1996–2007 | 12 | 10 | 12 |
| Entire function, including that branch | 71 | 40 | 55 |

The two new detections in the applied branch skip the alignment charge
and allow an equal slot when descending the arguments. All 15 additional
detections came from assertions. The remaining 16 sites cover the
separate local-variable rule and the unsupported pair fallback. The
uninstrumented suite passed all 150 named cases. No solver code changed.
