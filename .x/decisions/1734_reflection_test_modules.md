# 1734. Organize metaprogram tests by reflection responsibility

Keep the `metaprograms_test.exe` executable and its two suites.
Register cases from the tests for reflection queries, reflected
values, the TC interpreter, unquoted terms, tactics, generated
clauses, and reflection declarations. The existing reflection
headers and generated source fragments live in a shared test
module. The generated comparison keeps its seeds, digest, and
pinned Agda verdicts.

The 2,301-line runner becomes 11 lines. All companions fit within
540 lines. Native execution produces byte-for-byte identical
ordered progress for the 61 named cases and the differential
test against Agda 2.8.0 verdicts for 3,000 generated inputs.
The pinned build, `@fmt`, and `@lint` pass.
