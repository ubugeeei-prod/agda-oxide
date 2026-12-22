# Check local record patterns before leaving their opaque block

A pattern lambda in a local opaque definition may need a field type
from a flexible record parameter. Waiting for the enclosing clause can
hide a definition the pattern body needs for conversion. In a reduced
example the body checks refl at secret ≡ 0. After leaving the block,
secret is opaque again.

On crossing into a local opaque body, remember the first new meta.
Before losing its unfolding scope, run the ordinary lambda check in
creation order for pending pattern lambdas from this range with an
explicit, defined record domain. Settle the resulting obligations with
the usual local deferral. Do not restore the block after leaving it.
Finishing all metas here broke a local signature that learns its index
from the enclosing use. That trial was discarded.

Agda 2.8.0 with double checking and all four release modes agree on
same-block and explicit unfolding access, a named where clause,
a wrong value, two out-of-scope uses, an open goal and a recursive
call without a decrease. Both tactic modules still pass in reference
mode. The upstream structure identity application checks with Agda.
In ag2o the mismatch at 278:108 is gone but a comparison at 266:12
still fails. Which obligations outlive the block? No coverage credit.

The workspace check passed 8,821 tests and 476 specifications.
Function-universe used 1.2% more CPU in the first comparison and
1.2% less on repeat. The repeat on Substitution used 0.3% more.

See the [control measurements](../bench/history/2026_12_23_opaque_record_patterns/README.md).
