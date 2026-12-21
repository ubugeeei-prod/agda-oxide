# 3314. Inspect completed calls blocked on the same opaque definition

A retained call can produce a large stuck elimination. In unique
inference, first compare the original arguments when both results
stopped at the same completed opaque function. Require a completed
call and elimination, a stable opening and a read that needs no
replay. Failure still compares the results. An ignored argument
must not solve a meta or force a mismatch.

Can calls with long argument lists also use a read-only comparison
when inference can discard arguments? See the
[measurements](../bench/history/2026_12_21_completed_opaque_calls/README.md).
