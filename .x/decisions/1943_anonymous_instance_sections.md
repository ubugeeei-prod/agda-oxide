# Anonymous instance sections

Sibling `module _ where` blocks can print the same qualifier, while their
anonymous instances have different scopes. In the pinned stdlib-classes
package this made the addition and multiplication semigroups both
candidates while checking `Monoid-ℕ-*`.

Record the declaring section for each registered anonymous instance.
The candidate is visible when that section occurs in the current section
stack. A deferred instance search restores the stack from its use site,
alongside the names and instance bindings already captured there.

The reduced checks cover siblings with different values, a nested module
using an ancestor's anonymous instance, and rejection when an instance
escapes its scope. They also cover competing instances in the same scope
and across nested scopes. The [package and timing evidence](../bench/history/2026_12_15_anonymous_instance_sections/README.md)
records the checker results.
