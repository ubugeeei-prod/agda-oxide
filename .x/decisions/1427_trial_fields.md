# Charge constructor fields copied during instance trials

Recursive backtracking can grow a shared tree by replacing t with fork t t.
Renaming forces and copies each occurrence. Debit the step budget per field
while a solution trail is active, even when the trial later rolls back.
A search-depth diagnostic still requires completing the corresponding trials.

The regression in instances_test.ml fixes depth at 12. At 1,000 steps
the narrow variant reaches the depth diagnostic and the branching one
returns a resource error. At 100,000 both reach the depth diagnostic.
All four modes agree. At depth 28 with 10,000 steps the branching variant
previously exceeded eight seconds. The metered run stopped within 0.01 s
at about 10.4 MB. The rename and instance suites passed 27 and 89 cases.

Of 654 generated instance-search inputs, 652 completed with unchanged
verdicts across the change. Of these, 153 were accepted by both checkers,
480 rejected by both and 19 rejected only here (including C _ goals).
Two inputs timed out on both builds. Keep those outcomes separate from
agreement with upstream Agda.

## Cost on an unchanged result

Apple Silicon, pinned OxCaml, /usr/bin/time -lp, check --jobs 1
--diagnostics compact --eval-mode reference on Graded Type Theory
Definition/Typed/Substitution/Primitive/Primitive.agda with the project
and standard_library/src roots. All four runs printed the same 1,519
definitions. Executable SHA-256 prefixes identify the isolated comparison.

| Build | User s | Instructions (billions) | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| 96608483a0781760 | 9.80 | 70.662189 | 857817088 |
| bef020f2a717139e | 9.87 | 70.588130 | 859766784 |
| bef020f2a717139e | 9.98 | 70.634878 | 857522176 |
| 96608483a0781760 | 10.00 | 70.690000 | 857505792 |

Mean instructions fell 0.09%, mean user time rose 0.25% and maximum
RSS rose 0.23%. These samples do not establish a speed change.
