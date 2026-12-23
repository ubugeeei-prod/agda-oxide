# Keep retained calls apart and charge lookups by their weight

Two Cubical f92da774 modules that once passed exhausted the budget again:
`Homotopy.EilenbergMacLane.Properties`, inside
`Algebra.AbGroup.TensorProduct` at line 340, and
`Data.Rationals.MoreRationals.SigmaQ.Base` at line 379.

A search over the history put the first failure at
[2947](2947_record_module_aliases.md). That change only adds forwarding
definitions, which moves the numbers of later globals. The
[retained table](2331_retained_calls.md) chose one of 128 buckets from that
number, so an unrelated declaration could make two costly callees evict each
other. Let the table grow fourfold, up to 2,048 buckets, when a call would evict
another callee. A fixed table of that size cost 18% in four modules, since
every retraction starts a new one. It still starts with 128 buckets, on the
first call worth saving, and is released with its declaration.

The second failure began with
[sharing unique calls](2887_cubical_path_calls.md). One run made 17.6 million
comparisons with stored arguments. They were charged 54.4 million of the
100 million steps, though 11.6 million of them found a result. Every compared
node cost as much as a reduction. Charge a step for eight nodes instead. A
comparison still visits at most 96 nodes and a lookup at most four
candidates, and the call making the lookup is charged as before.

Raising the least cost of a saved call to 16,384 steps also repaired the
second module, but `Algebra.Algebra.Univalence` then failed. The threshold
stays at 1,024.

All three modules pass together in 17 to 28 seconds. Can the arguments of
repeated calls share storage more often, so that equality needs no walk?
