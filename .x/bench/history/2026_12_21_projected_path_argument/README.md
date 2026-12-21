# Expose a projected argument at path endpoints

The [ABBA runs](controls.tsv) compare `2794ab137` plus
`80fdb8c76` with the same build plus endpoint abstraction.
With Cubical `f92da774` as the second include, both checked
32 definitions in Instances.BinProduct.Redundant.Assoc.ToRight.
Mean elapsed time went from 9.350 to 8.320 s. Mean user time
went from 6.885 to 6.895 s and peak RSS rose from 415,055,872
to 416,399,360 bytes.

Agda 2.8.0 with double checking and the checker both accepted
seven reduced examples and rejected nineteen. A later domain
depending on the observation is still conservatively rejected.
The adjacent Agda example checked with both tools, with 12
definitions reported by ag2o. The combined build passed lint,
2,561 native cases and 30 module system output comparisons.
Cubical.CoData.Delay checked 100 definitions in each evaluator.
