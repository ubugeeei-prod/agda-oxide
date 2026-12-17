# Refresh pattern lambda captures after a nested split

The [four Club controls](../2026_12_18_adjacent_signatures/README.md)
checked identical outputs on b4942cba2 (previtBin) and the new checker
(refinedBind). All runs took 0.55 seconds in the [first group](controls.tsv)
and 0.54 in the [repeat](repeat.tsv). Peak RSS over both groups fell
from 63,455,232 to 63,356,928 bytes. These controls check existing successes,
not the previously rejected nested bind.
