# Keep closed recursive constructor tails finite during readback

The [agda-core controls](../2026_12_18_mutual_proofs/README.md) compare
release builds of 07fd91249 (outer) and this change (finite).
Output agreed throughout.

The [first group](controls.tsv) took 1.36 and 1.35 seconds before,
1.35 and 1.34 after. The [repeat](repeat.tsv) took 1.36 and 1.32
seconds before, 1.33 and 1.32 after. Retired instructions increased
slightly. Peak RSS rose from 87,998,464 to 88,408,064 bytes across
the two groups. The other three package roots reached the depth
limit before this change and now check within the same limits.
