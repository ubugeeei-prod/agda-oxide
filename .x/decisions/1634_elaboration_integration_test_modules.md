# 1634. Divide the elaboration integration suite by judgment

Keep `elab_test.exe` as the integration test executable. It runs
the existing elaboration and interval differential suites. The
elaboration cases now register from modules covering core
judgments, paths and partial elements, composition and splits,
indexed transport, Glue and squares, constructors and faces,
transport through type families, and Kan primitives. The existing
source checker, diagnostic assertions, and cubical fixtures live
in a shared test module.

The original integration file had 4,499 lines. Its driver and
companions range from 12 to 615 lines. The pinned native build,
`@fmt`, and `@lint` pass. Ordered progress output is byte-for-byte
identical for the 125 elaboration cases and the interval differential
case, which compares 3,000 generated expressions with pinned Agda
2.8.0 verdicts.
