# 3306. Apply constructor modules with their enclosing section

A datatype's constructor module inherits the enclosing section,
while the datatype parameters remain arguments of the constructors.
Retain section identity and arity through aliases. Preserve the
remaining telescope after a partial application and require the
exact enclosing parameters for instance shorthand. Keep constructor
resolution and the final type check intact.

Do the dependent free category modules also need additional limit
constructions before their constructor modules can be checked? See the
[measurements](../bench/history/2026_12_21_constructor_module_sections/README.md).
