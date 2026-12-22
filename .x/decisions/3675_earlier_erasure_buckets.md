# Protect completed erasure visits before sharing short openings

A long erasure walk can evict its completed branches while following
nested pairs with identical prefixes. Switch to the existing sixteen
slot buckets at 16,384 visits. Keep the 8,192 slots, full hit checks,
completion requirement and the 65,536 threshold for cheap openings.
The latter can retain more closures (see decision 3413).

With Equality's Nat.Wrapper as root, moving only the opening threshold
to 16,384 or 1,024 still exhausted the budget in Bag-equivalence.
Moving only the bucket threshold let the import finish in 98,962,066
steps under the unchanged 100 million limit in a diagnostic build.
The release now reaches the unsolved function at Nat/Wrapper.agda:187:5.
This leaves the root uncredited. Can the application determine how
to unpack the two elements of the vector?

Direct reference checks of Bag-equivalence with the manifest roots
succeeded at 1,009 definitions in both releases. A then B used 57.54
and 59.95 seconds of user CPU, 640,221,184 and 638,500,864 bytes peak
RSS and 541,662,868,001 and 541,168,671,891 retired instructions.
The individual runs show a CPU increase. Wall time was disrupted by
host sleep, including one of the alternating Substitution runs.

Check alternating pairs at depths 14 and 20, including a separate
erased leaf that must still fail. The focused meta suite passed 202
cases plus the level differential. The incremental check passed
8,832 native tests and verified 477 safe specifications.

See the [control measurements](../bench/history/2026_12_23_earlier_erasure_buckets/README.md).
