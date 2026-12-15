# Check module instance domains during elaboration

Agda checks the output of a typed instance parameter after exposing its
hidden arguments. A token check cannot tell whether a name unfolds to an
explicit function. Refusing every parameter with warnings promoted to errors
blocked both whiskering modules in Cubical Mini and Kitcat's Graphical.

Use the same domain walk as for function types in the module telescope.
Check a shared annotation once, at the preceding context level. A definition
or local head is eligible. An explicit argument or sort raises the respective
instance warning. Keep unresolved heads undecided when that warning is fatal.
Datatype, alias and lambda binders still need independent coverage.

See the [package runs and controls](../bench/history/2026_12_16_module_instances/README.md).
The comparison includes other changes between builds and cannot isolate
the cost of forcing the domain.
