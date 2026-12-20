# Check a projected function at its complete hidden type

A reduced case from Graded Type Theory's
`Substitution/Introductions/Pi-Sigma.agda` at 254:117 puts a
function projected from a pair into the last field of an overloaded
constructor. Matching an equality has just copied two indices.
Applying fresh implicits to the function formerly left a hole.
The changed checker accepts the two overloaded controls and rejects
both a different result type and the unambiguous constructor without
an annotated case result, matching Agda 2.8.0 with double checking.
The latter fails with an unsolved implicit here and a hiding mismatch
upstream. A broader trial changing the scope of fresh metavariables
accepted this negative control and was discarded.

The lint audit and 1,734 named cases passed. The [alternating runs](controls.tsv)
compare the release at d9301920e (A) with this change (B) on
Equality's `src/Function-universe.agda` using one job in reference
mode. Each checked 1,495 definitions. Mean user CPU was 3.468 and
3.450 s. Peak RSS rose from 277,168,128 to 277,839,872 bytes.

The unmodified `Pi-Sigma.agda` passed in reference mode with 2,876
definitions, 139.04 s elapsed, 137.26 s user and 2,812,329,984
bytes peak RSS. The upstream ordinary check also passed. This trial
adds no coverage pending the other evaluator runs.
