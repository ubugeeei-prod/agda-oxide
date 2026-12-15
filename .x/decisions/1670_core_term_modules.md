# Keep core exceptions and public types in Term

Separate values and literal ordering, store representations and cache
setup, and structural occurrence scans. Term keeps the entry points
that allocate stores or raise the kernel exceptions. This preserves the
names used by exception printers. Keep the level constants and explicit
binder constructor with store creation so the compiler can share the
constant level types. Keep the local binder visitor with the recursive
scans. See the [allocation and timing comparison](../bench/history/2026_12_15_core_term_modules/README.md).

A signature inferred through Dune's module alias exposed the private
value types. Use an explicit structural signature from Term_values
and declare the other public types in Term. Check both directions of
module inclusion on the compiled Dune interface and the original source.
This checks the local callbacks, four polymorphic layouts, stateless
operations and zero-allocation contracts as well as ordinary types.

Keep one executable each for the term and renaming suites. Compare
the syntax of every complete case registration with the compiler parser.
All 29 term and 27 renaming expressions match in order. Their native
traces match byte for byte. The downstream core and evaluator suites
passed another 12 and 140 cases. All new files fit the migration limit.
The largest implementation now has 647 lines and the largest test 495.

Agda 2.8.0.2 checks the adjacent models of copied-name order, cache
reset and rigid occurrence precedence in safe mode without K and with
double checking. Native tests cover the implementation separately.
