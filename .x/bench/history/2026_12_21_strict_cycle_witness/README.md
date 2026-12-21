# Prove strict descent before closing large call graphs

Compare the release at `73142ed6f` (a) against the same release
with this change (b). [ABBA runs](cycles.tsv) cover 128 direct
calls in 32 functions. The positive graphs have 37 definitions
and require one or two stages respectively. Their mean user
times changed from 0.115 to 0.010 s and 0.190 to 0.010 s.
Adding an unguarded self-call still fails termination at f0.
The negative cases took 0.140 to 0.140 s and 0.220 to 0.225 s.
Peak RSS on the second negative changed from 28,606,464 to
28,622,848 bytes. The [PerfectMaps control](controls.tsv)
checked the same 399 definitions with default checker limits,
1.560 to 1.565 s user and peak 150,061,056 to 150,126,592 bytes.

Agda 2.8.0 with double checking and all four evaluators with
the change on `b65ec5b43` agreed on the four source cases.
Lint and 127 size-change, matrix and termination cases passed,
including 2,592 differential graphs and the existing 1,500
generated termination cases.

The real Definition.Typed.Decidable.Internal block has 233
retained matrices. Replaying them found a witness in 8,139
work units. Adding a nondecreasing self-call defeated that
search. The pinned source now reaches the ambiguous constructor
at 2080:13 after the previous closure exhausted its edge budget.
No package credit follows from that partial result.
