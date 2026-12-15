# 1594. Organize expression tests by related judgments

Keep `expression_test.exe` as the entry point for all expression
cases. Its `expression` suite registers cases from separate modules
covering dependent arguments, paths and relations, erasure and
conversion, binders and do blocks, records and instances, and
projections and notation. Each module uses the same source case
helpers and participates in the existing test target.

The previous file had 3,202 lines. The driver is eight lines, and
the six case modules range from 303 to 637 lines. The separation
preserves the bodies and order of the 112 cases.

The pinned native build, `@fmt`, and `@lint` pass.
Running the target with `AGX_TEST_PROGRESS=1` yields byte-for-byte
identical output, including every case label in order and the
total of 112 named cases.
