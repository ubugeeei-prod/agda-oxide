# Pool the compiler fee across guarded evaluator bodies

The [successor experiment](1292_eval_jit_successor.md) could measure
allocation per pair but had to infer execution costs from a whole
checker and compiler. The checker can already publish one plugin. A
different question is which complete bodies should pay for that plugin
when a guarded interpreter is available. A limit on the number of sites
does not capture a body with eleven operations competing against two
others with five and three.

## Decide before generating body code

Use [Admission.select_bodies](../../agda-oxide/semantics/jit/eval/admission.mli)
at preparation. Pass independent offers net of each body's marginal
setup, a common fixed cost and an operation budget. Use the difference
between two ways of running the same guarded plan. A plan already paid
for by the interpreter contributes no extra setup. Leave unpriced bodies
on that interpreter. If two offers share another fee or include one
another's savings, resolve that dependency before calling the selector.
This model only prices one common charge. The existing leaf scheduler
still handles groups of identical schedules.

Choose the maximum net saving and emit only for a strict surplus over
the fixed cost. Model the code size as the sum of whole body widths.
This budget bounds planned operations. The caller must still bound
operands, emitted bytes, code lifetime and compiler resources. Neither
a profitable estimate nor a slot in the result establishes validity.
Install compact slots behind the same solution, scope, visibility,
environment and depth checks. A miss keeps the reference fallback.
No selection work occurs during dispatch.

This follows the guard and evaluator trust requirements of
`dependent-jit-language-spec-v0.1.md` §§14.5–14.7. The experiment uses
private TrustedEval runs and separate comparisons with the reference
evaluator. Keep prices, demand projections, dynamic loading and the
counter binding out of the installed checker. User program compilation
is outside this decision.

## Bound selection work

Reject more than 512 inputs or a budget outside 1 through 512. Scan
once for a sufficient upper bound and the total width of eligible
bodies. Return all when they fit. For equal widths under contention,
reuse the ranked site selector. For mixed widths, compare taking or
skipping each body by descending capacity. A gain density heuristic
can lose, for example with eight slots and offers (width, gain)
`(3,5), (4,6), (4,6)`. Keep the previous choice on a tie.

For total eligible width `W` and budget `B`, a prefix of width `w`
never needs a capacity below `w − (W − B)`. No remaining suffix can
use that much of the budget. Above `w` the prefix already fits.
The live range contains at most `1 + min(B, W − B)` columns. Expand
the upper end by inheriting the previous optimum. Store decisions
as packed bits in this range and clamp the remaining capacity to
the prefix width on recovery. Share two-word arithmetic with the
schedule selector. No winning sum has to fit in a single machine word.

The [specification](../../agda-oxide/semantics/jit/eval/admission.agda)
proves the optimum of the natural number recurrence is feasible and
bounds every feasible gain. The [score model](../../agda-oxide/semantics/jit/eval/score.agda)
proves carry normalization and lexicographic comparison for bounded low
words. Native tests compare the implementation to all subsets for
54,432 small input and budget combinations, then exercise machine
limits and multiword recovery. These checks leave the refinement of
the packed loops and the generated evaluator to future work.

## Evidence and limits

On [Woset](../bench/history/2026_12_14_eval_jit_batch/README.md),
emitting, compiling and loading three measured bodies together took
55.3–55.9% fewer counted instructions than three separate builds.
One hundred percent of the calibrated fee is charged even when only
one body fits. The combined estimate first pays at 1,359 recording
windows. At that horizon each separate estimate declines. The short
prefix cannot recover the fee. Over 523,636,858 evaluator steps, both
orders saved 1,703,187,000 allocated bytes after installation against
interpreting all plans. The execution instruction differences have
opposite signs.

The restricted range cuts the 512-body selection with one excess
operation from 15.17 million instructions to 0.33 million. It adds
about 270 instructions in the three-body contested case. Revisit the
model with more varied inputs and a demand forecast independent of the
test cutoff. It remains open how to price nonadditive compiler work,
nested hits and uncertain demand without double counting.
