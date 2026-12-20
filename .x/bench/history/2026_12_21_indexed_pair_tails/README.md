# Preserve free projections between indexed pair fields

Graded Type Theory's weak sum introduction now reaches 130:28
instead of 127:26. The second singleton now infers its hidden family.
The following case has two adjacent fixed heads. It is still pending.
A shorter variant with a literal zero as a constructor index still
fails to split a projection. Neither partial result adds a path.

Both the small and long singleton examples with a free index on
the first constructor passed Agda 2.8.0 with double checking and
the release checker. A wrong equality and a hole failed in both.
The combined run passed lint and 1,947 native cases. The inverse
allocation check reported 80 bytes over 100,000 iterations.

Compare f198b3888 (A) and this change (B) with one job and compact
diagnostics. Both outputs agreed in each ABBAABBA run.
[Function-universe](controls.tsv) checked 1,495 definitions. Mean
user CPU went from 3.240 to 3.215 s and maximum RSS from 278,200,320
to 277,594,112 bytes. [Substitution](substitution.tsv) checked 154
definitions. Mean user CPU went from 1.6625 to 1.5975 s and maximum
RSS from 203,554,816 to 203,685,888 bytes.
