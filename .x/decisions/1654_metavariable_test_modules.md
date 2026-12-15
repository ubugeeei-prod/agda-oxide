# 1654. Organize metavariable tests by solution behavior

Keep the `metas_test.exe` runner and its two suites. Register
the named cases from modules covering path solutions, inferred
levels, inversion, datatype inference, scoped solutions, and
projection solutions. The two groups that construct polymorphic
examples share the same existing level prelude.

The 3,350-line original becomes a ten-line driver and companion
modules of at most 633 lines. The pinned build, `@fmt`, and `@lint`
pass. Ordered progress matches byte-for-byte for the 105 named
cases and the differential test against Agda 2.8.0 verdicts
for 1,500 generated level constraints.
