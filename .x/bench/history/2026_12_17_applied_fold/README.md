# Applying a fold result

Compare the release checker at dbde5aa83 (A) with the
[application ordering change](../../../decisions/2402_applied_fold.md)
(B). Each process checked the [eight Cedille controls](../2026_12_17_cedille_aliases/additions.txt)
with one job, compact diagnostics, no libraries and explicit includes for
IAL and Cedille src. All four outputs were byte-identical.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 0.39 | 0.33 | 68403200 | 3708771665 |
| B | 0.35 | 0.32 | 68304896 | 3688034724 |
| B | 0.35 | 0.32 | 68321280 | 3670630007 |
| A | 0.34 | 0.32 | 68419584 | 3658255484 |

The two B samples fall inside the observed range of A for wall time,
user time and instructions. Peak RSS differed by less than 128 KiB.
The control set excludes the newly accepted subst and ctxt modules
because A stops before completing those checks.
