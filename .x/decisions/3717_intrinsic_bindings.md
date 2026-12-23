# Exercise primitive families through source declarations

After a08a0aa0d the inventory requires tests alongside each of
eight extracted modules. Check the operation through the source
boundary, including the declared type and the builtins it needs.
Keep the [builtin request tests](3716_builtin_requests.md) separate.
Their decision moved to 3716 after a concurrent addition used 3715.

The release suite passed eight cases. In standalone checks
Agda 2.8.0 with `--double-check` agreed on the five positive and
eight negative inputs. The positive examples use the imported
operations when the defining module has already installed them.
The negative examples include an unknown operation, a missing
float type, reversed arguments, a wrong container element and
incorrect arities.

In separate probes Agda rejected attempts to redeclare
primStringToList, primStringAppend, primFloatMinus and
primMetaToNat with the correct type after importing their
defining modules. The checker accepted them. How should the
interface retain these bindings across imports?

No package roots are added here.
