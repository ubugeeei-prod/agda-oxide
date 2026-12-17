# Wait for a binder domain through grouping parentheses

At Cubical f92da774, Homotopy.EilenbergMacLane.Properties failed at
625:68 in a lambda containing `(isOfHLevelTrunc (4 + n) _ _)`.
Removing the parentheses let the application wait for the binder domain.
Until that domain is known, instance search cannot rule out local fields
when resolving the overloaded numeral.

For the existing Cubical flexible-domain scheduling test, follow grouping
parentheses to an application and charge a step per layer. Keep the original
syntax for checking. Only an ungrouped application can still take the
separate pointwise path shortcut. Instance resolution and conversion retain
their existing obligations.

Agda 2.8.0 and all four modes agreed on the grouped, ungrouped, doubly
grouped, annotated and explicit-successor variants. All rejected the
wrong numeral, absent instance and competing instances. The grouped
reduction took 1,151 steps in each mode and exhausted 1,150. The forced
core, elaboration and upstream verdict suites passed 3,197 cases.
See the [control timings](../bench/history/2026_12_17_grouped_numerals/README.md).

The original file now reaches an unsolved argument at 697:40.
Do not count it as covered.
