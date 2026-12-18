# Keep nested record arguments through rewrite chains

A local split can close over both a record and the record in its
field. If the field proof changes family twice, rebuilding the original
pair of records from the final proof gives an ill-typed argument. Extend
[the single rewrite rule](2540_rewrite_record_arguments.md) to chains
when the anonymous context contains a nested eta record. Preserve the
original record arguments from the first rewrite and keep the separate
fields at their rewritten types. The generated telescope still goes
through the kernel.

Agda 2.8.0 with double checking and agda-oxide agree on the two-step
Pack example and reject the old family. Applying the rule to every
chain regressed NonCumulative.Ascribed.Soundness.Realizability. The
narrow version checks its 467 definitions and Mint.Soundness.Box and
Substitutions (402 and 418). Mint.Soundness.Pi still fails at line 349
after an intervening split. No package count changes here.

See the [control measurements](../bench/history/2026_12_18_nested_record_rewrite_chain/README.md).
