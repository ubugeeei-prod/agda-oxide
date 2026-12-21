# Refine a record index using an earlier second projection

The [projection ABBA runs](projections.tsv) compare
`6e63ced62` plus the callback change in `d306c1b06` with
that build plus this refinement. A positive control checked
889 definitions at 0.03 s mean user time in both builds.
Peak RSS went from 29,147,136 to 29,081,600 bytes. The
negative still rejected the equality at 906:7, taking 0.03
to 0.02 s with peaks of 29,147,136 and 29,114,368 bytes.
The [PerfectMaps control](controls.tsv) checked 399 definitions.
Mean user time fell from 1.585 to 1.480 s, while peak RSS
rose from 149,487,616 to 150,339,584 bytes.

In 21 small examples compared with Agda 2.8.0 using double
checking, seven additional positives checked, one positive
and nine rejections were preserved and four cases involving
disabled eta, hidden or erased fields remain unsupported.
Six further dependent field cases agreed. Lint and 109
index cases passed. Definition.Typed.Decidable.Internal
advanced from 2802:42 to a distinct let at line 3398.
