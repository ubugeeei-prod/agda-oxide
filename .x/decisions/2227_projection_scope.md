# Select the path projection entry once per evaluation scope

Use the single-closure entry for [path projections](2226_projection_tails.md).
The former experiment probed general lambda application. The
[caller samples and dispatch counts](../bench/history/2026_12_16_projection_scope/README.md)
show that the observed successes also pass through instantiation in
the path evaluator, unifier or readback. Keep ordinary applications
free of body probes. The installed evaluator and RuntimeJIT stay
unchanged.

The field table sets one flag while preparing an adjacent plan whose
functions are in the tail and whose width covers the path arguments.
Consult [`has_body_candidate`](../../agda-oxide/jit/eval/projection_inputs.mli)
after preparation until it first returns true. A dormant table belongs
to the existing Glue profile. Transfer it to the active slot at that
point. Discard both with the enclosing read-only scope. This costs
one word per table and one per profile. There is no table scan, new
retained environment or per-lambda history. Direct instantiation
still pays a single null check on the inactive path.

Eviction can leave the flag set. The flag predicts work and grants
no permission to reuse a result. Check the two current slots, solution
bodies, global definitions, point, level atoms and captures on each
attempt. A decline leaves the original closure, point, depth and fuel
available to the ordinary entry. After commitment, enter the lambda
once and propagate any failure. The caller-owned entry remains
available inside an existing frame.

On the 600M Simulation prefix the new driver avoided 4,343,429 probes
and kept all 7,153,498 early hits. Whole-checker instructions fell
0.029% against the previous build. Allocation grew by 1,488 bytes.
This input reached its resource limit. Hexagon, Sn and Nat completed
with no body attempts. Their instruction medians fell 0.054–0.066%
against the previous build and ranged from −0.006% to +0.019%
against a build with no body hook.

Moving the entry and checking the final variable pair explain most
of the saved probes. Waiting for the first viable plan removed only
92 additional calls at 100M. It removed the remaining calls on the
controls. Keep that O(1) hint and avoid a second admission history.
The next performance question is how much work remains on successful
openings when unification immediately consumes the projected value.

This follows the guard and lifetime rules in the dependent JIT language
specification v0.1, sections 14.5–14.7 and 22.4. The [Agda model](../../agda-oxide/jit/eval/projection_inputs.agda)
assumes a sound current guard. The [native tests](../../agda-oxide/jit/eval/projection_inputs_test.ml)
exercise the two frame conventions, eviction, changed inputs and
resource exits. The private driver also compares sampled ordinary
replays.
