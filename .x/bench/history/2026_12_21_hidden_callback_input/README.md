# Wait for the hidden input of a local callback

The [callback ABBA runs](callbacks.tsv) compare `6e63ced62`
with this change. A file with 120 local maps checked 608
definitions. The negative variant still failed at 501:7
with an incorrect equality. Mean user time was 0.01 s
throughout. The first baseline elapsed time of 1.14 s was
an outlier. Peak RSS changed from 25,788,416 to 25,821,184
bytes for acceptance and 25,788,416 to 25,853,952 for rejection.
The [PerfectMaps control](controls.tsv) checked 399 definitions
with mean user time 1.540 to 1.555 s and peak RSS 149,422,080
to 149,340,160 bytes.

Agda 2.8.0 with double checking and the checker agree on the
single-binder reproductions and reject the negative examples.
An explicit two-binder variant remains unsupported. The pinned
Definition.Typed.Decidable.Internal reached the distinct projection
equation at 2802:42 after the callback at 2208:53. The combined
candidate on `99659be1c` passed lint and 1,040 native cases.
