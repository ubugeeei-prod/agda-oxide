# Resolve the instance blocking a projection

In HITs.Truncation.FromNegTwo.Properties the numeral in an index
uses a Number instance. Reducing the indexed result before selecting
`.snd` can block on that instance. A record was visible when using
the zero constructor directly, but remained hidden behind the
overloaded numeral.

For ordinary and overloaded postfix fields, try the pending relevant
instance identified by the blocker. Force the same receiver type
again only after successful resolution removes that obligation.
Keep the existing field lookup, visibility and unknown type checks.
An index computed by a different converter can still select a
non-record type.

[Checks and timings](../bench/history/2026_12_13_indexed_projection/README.md)
include a shifted converter and an ambiguous instance. Improving the
diagnostic for the latter remains open.
