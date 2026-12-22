# Keep trailing operands of a projection with an opaque receiver

Reducing an opened relation can expose a projection of a function result.
The checked receiver may have lost argument syntax, for example when
an alias applies the function to `1 + 2`. Keep that receiver opaque.
Recover the field type from the checked rigid spine, then instantiate
each dependent result with the actual operand. Require the visible
operands to have representable syntax and relevant, retained binders.

Agda 2.8.0 with double checking and all four release modes distinguish
an addition in either argument from the literal 3. An incompatible
proof still fails. Inspecting the application inside the aliased
receiver remains unsupported, even when Agda accepts it.

Equality's `Tactic/By/Parametrised/Tests.agda` now reaches the missing
marker diagnostic at 52:13. The module copy of the marker still needs
its original name and fixed arguments. No coverage credit changes.
The focused suites passed, as did 8,813 native tests and 476 safe
specifications. The repeated controls had higher mean CPU times for
both workloads, with instruction counts differing by less than 0.2%.

See the [control measurements](../bench/history/2026_12_23_projected_relation_operands/README.md).
