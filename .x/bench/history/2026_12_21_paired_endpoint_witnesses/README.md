# Infer both endpoints of a split pair of indexed witnesses

The pinned Graded Type Theory substitution for Identity used to stop at
319:38. With this change it reaches a separate implicit argument at
360:42 (149.85 s elapsed, 132.00 s user CPU, 2,815,639,552 bytes maximum
RSS). Ordinary Agda 2.8.0 accepted the file with cached imports in
28.58 s. No file is counted for this partial result.

The reduced pair infers the two endpoints. A wrong constructor argument
and a hole still fail, as with Agda 2.8.0 and double checking. Lint and
1,653 named cases passed alongside the local split change. The combined
release checked the Slice index and Construction in reference mode.

The [eight runs](controls.tsv) compare 360562e35 with this change on
Equality's Function-universe, one reference worker with compact
diagnostics. Both builds checked 1,495 definitions. Mean user CPU rose
from 3.1725 to 3.1900 s and maximum RSS fell from 278,855,680 to
278,609,920 bytes. Other jobs ran concurrently.
