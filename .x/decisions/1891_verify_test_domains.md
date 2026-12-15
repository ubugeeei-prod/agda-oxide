# Name verifier test subjects inside each suite

Bind `Feature` where the feature cases are registered and `Stamp` in the
proof stamp suite. The binding identifies the implementation under test
while keeping its call sites short. Give outcome and known-acceptance
fixtures their record types where the test constructs them, so the field
names can be read directly alongside the expected values.

The feature suite passed 23 named cases and the proof stamp suite passed
seven. Progress traces from both suites matched their baselines byte for
byte, including the case names and order. The verifier test alias, format
check, workspace lint, and 666-line audit also passed.
