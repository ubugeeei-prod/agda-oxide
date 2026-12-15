# Residual wrapper parameters

The [preceding benchmark](../2026_12_15_record_submodules/README.md)
now gives Wrapper a second explicit natural argument, supplying zero
only when naming Applied.M.R. The qualified projection still accepts
the receiver. Eight interleaved pairs compare 97c3a8be3 (ft6) and this
change (pc1) with the same toolchain and measurement command.

All 963 definitions passed Agda 2.8.0 and both checkers. Output bytes
match. In the [raw measurements](partial.csv) mean wall time rose
21.25 to 23.75 ms at 10 ms resolution, user time was 10 ms for both,
and peak RSS rose 0.22%. Retired instructions increased 0.87% on this
workload of 240 partial applications that now retain extra parameters.
