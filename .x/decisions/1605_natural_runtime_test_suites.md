# Group natural runtime tests by behavior

The natural runtime test still runs all 103 named cases in one native
executable. Its compiler entry and basic word cases dispatch to suites
for folds, strides, division, signatures, records, and arenas. All
suites use the same erased front end and compare the same expected
values across portable and native modes where the original cases did.

The production dependencies and build modes stay the same. The largest
suite is below 666 lines.
