# 2863. Compute adjacent Glue transports with empty inner extent

At empty extent the inner transport places no further restriction
on the outer coordinate. Admit this case for Glue when its source
is a constructor or a literal. Keep the universe rule unchanged and
continue rejecting distinct free coordinates.

Eliminating the inner transport also needs to accept points of a
parameterized base. Use the same independence and saturation checks
as for boxes in [2862](2862_parameterized_fibre.md). Preserve the
correction box even when its face is empty. PinSn still stops at the
winding computation on line 271. See the
[measurements](../bench/history/2026_12_20_cubical_empty_inner/README.md).
