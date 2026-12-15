# 1674. Organize application-head tests by argument inference

Keep the `heads_test.exe` runner and its three suites. Separate
the cases for hidden arguments, later operands, dependent results,
pattern arguments, and field and quote scope. The generated erasure
and irrelevance cases each keep their own module and use their
existing pinned Agda 2.8.0 verdicts.

The 3,151-line file becomes a ten-line driver and companions
of at most 649 lines. The pinned build, `@fmt`, and `@lint` pass.
The 80 named cases and both differential tests on 6,000 generated
inputs produce byte-for-byte identical ordered progress.
