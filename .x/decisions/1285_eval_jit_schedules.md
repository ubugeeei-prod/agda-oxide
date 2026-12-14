# Price each shared EvalJIT function once

Extend [site admission](1284_eval_jit_admission.md) with a price for
each function actually shared by [the batch emitter](1283_eval_jit_rules.md).
Use evaluator steps, retired instructions, bounded work and allocation
to evaluate changes on a busy development machine. Keep the cost model
independent of the instruction set and the host counters. This is a
checker experiment following *Demand-driven checking and JIT language
specification v0.1* §§14.5–14.7 and 22 and the [JIT attribution
rule](1014_jit_attribution.md). The installed checker, trust settings
and user-program JIT remain unchanged.

## Charge the code the caller will generate

Keep a site's expected saving after its own guard, misses, fallback
overhead and installation costs. For a positive offer, identify its
function by the action and ordered operand instructions used by the
emitter. Pass only these to a borrowed pricing callback. Compare no
captured environments, head identities, solutions or residual terms.
The code uses each guarded site's actual head and operand table. Reuse
the same sorted indices to emit functions and recover original slot
order. Recheck the original guards on every activation. Share neither
guard outcomes nor values. Do not use a batch-local shape as a cache
key across evaluator lifetimes.

Subtract the function price once from the sum for each used schedule
and a common fixed cost once from the selected batch. Demand a strict
surplus. Keep the independent selector when prices have already been
charged. Only use shared pricing if the corresponding code is actually
shared. A fee for each inlined copy still belongs to its site.

## Bound the selection work

Remove sites with no positive saving. Drop whole groups that cannot
cover their own price even if all their sites are used. If the
remaining sites fit, every additional positive site in a paid group
increases savings. Otherwise deduct each singleton charge and rank
by site saving, breaking ties by input position.

Let `h` be the highest excluded saving. Subtract `h` from every site.
All selected sites now have nonnegative adjusted savings. Every
excluded site has nonpositive adjusted savings. If the selected
members of each used group still cover its fee, the choice maximizes
the adjusted total independently in each group. It also fills the
limit, so adding back `h` for each slot cannot improve another choice
relative to it. A single group needs only a check of its best prefix.

If this test fails, consider zero or a ranked prefix of each schedule.
For a given number of sites the best prefix always maximizes the sum.
Merge independent offers into one prefix. Accumulate the best score
per slot count in descending order to avoid taking the same group
twice. Store the prefix lengths to recover the winning subset. The
two-word score uses base `max_int + 1` for the low word. Its carry is
bounded by 512 sites, even when individual offers reach `max_int`.

With `n` candidates, `p` positive sites, `g` competing groups and
`L` slots, common preparation costs O(n + p log p) time and O(n)
scratch with at most eight operands per schedule. The exact fallback
adds O(p L) time and O(g L) scratch. The product is capped at 262,144
by the existing 512-site limit. No selection work survives into
dispatch. The [Agda specification](../../agda-oxide/semantics/jit/eval/schedule.agda)
proves the single-charge comparison for a chosen group over naturals.
The ranking argument above and the executable subset tests are
separate from that proof.

## Evidence and limits

The [measurements](../bench/history/2026_12_14_eval_jit_schedules/README.md)
found seven schedules among 14 Woset leaves. Sharing all seven reduced
compiler instructions by 7.64% against inlining every leaf, but the
checker retired slightly more instructions and the artifact grew.
The hottest pair could cover one function after 2,426 forecast
windows. Independent pricing required 4,851. Only the intermediate
range changes the choice. The short forced stop showed a net penalty
and the longer stop a small saving. Neither completes Woset.

On 512 sites competing for 64 slots, two distributions needed 82–84%
fewer instructions to select and emit than the initial grouped selector.
An adversarial split still needed exact comparison. It used 23% fewer
instructions but allocated more scratch. Group pricing costs more
than independent pricing on many equal-output batches. Keep it opt-in.

Prices came from repeated runs of one workload. A first live input can
misrepresent later ones, compiler costs interact, and the fitted second
site charge reached zero. What additional schedules can repay their
measured miss, setup and calling costs on independent revisions? How
often does the exact fallback run on larger real batches? Recheck both
before considering automatic deployment.
