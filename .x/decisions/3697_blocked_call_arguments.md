# Compare the arguments of calls blocked on one definition

At 607:43 in Circle.Construction, conversion compared two applications
of Tℤ-induction with eight arguments. Both images stopped on the
same definition. Two assignments had advanced the solution counter
from 58,435 to 58,437. Reusing earlier openings was no longer an
option. Sampling showed over 90 million steps at this one origin
in the signature of the final computation rule.

Use [fresh argument inspection](3692_deferred_call_arguments.md)
also for two nonempty blocked images with the same completed head
and the same completed definition blocking reduction. Keep the
existing guards for comparing copies after a solve. This branch
neither opens a sealed definition nor reuses any earlier answer.
Only a replay-free match of the original inputs suffices. On failure
compare the images as usual, since an argument can be discarded.

The four-mode regression wraps a deferred application in an opaque
function. It observes reduction for a different result, a discarded
argument, endpoint reading and a hole that must stay unassigned.
Equal arguments up to eta need no reduction of the enclosed call.
The evaluation and unification suites passed 226 and 428 cases.
The incremental check passed 9,333 native tests and 477 specifications.
Equality's Parametrised.Tests and Propositional checked 280 and 236
definitions.

With one job, reference evaluation and `OCAMLRUNPARAM=o=25`,
the previous build exhausted the default budget in 45.38 user
seconds at 1,224,310,784 bytes peak RSS. The new release checked
all 206 definitions in 41.16 user seconds at 1,304,117,248 bytes peak RSS.
Peak RSS rose on the completed run. Track coverage separately.
Which importing roots also finish?

See the [control measurements](../bench/history/2026_12_23_blocked_call_arguments/README.md).
