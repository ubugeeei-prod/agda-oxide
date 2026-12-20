# Keep the free tail after two index equalities

On Graded Type Theory's Identity substitution the reference release
advances from 360:42 to a separate implicit argument at 1003:9 in
150.65 s elapsed, 132.30 s user CPU, 2,813,706,240 bytes maximum RSS.
The path remains uncounted. Ordinary Agda 2.8.0 accepts the file.

The reduced application failed inference before this change. It now
passes. Supplying evidence for the wrong endpoint or leaving a hole
fails in both the checker and Agda 2.8.0 with double checking.
Lint and 1,114 named cases passed, including checks of the owner,
field identity, bound slots and use of the original argument list
by existing metavariables.

The [eight runs](controls.tsv) compare c4bac528a with this change
in compact reference mode with one job. Both checked all 1,495
definitions of Equality's Function-universe. Mean user CPU decreased
from 3.145 to 3.105 s and maximum RSS increased from 278,183,936 to
278,216,704 bytes. Other jobs ran concurrently.
