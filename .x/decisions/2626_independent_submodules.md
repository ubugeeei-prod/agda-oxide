# Keep independent submodule parameters on reexport

A module taking one natural can publicly open a parameterless sibling
containing a submodule that takes another natural. Applying the exporter
to one and the submodule to two used to produce one. That allowed a
false reflexivity proof. Agda 2.8.0 rejects that proof and accepts two.

Leave a parameterized submodule alone when its section is independent
of the applied module and has no shared enclosing parameters. Continue
specializing children declared in the current section. When an opened
module has no direct definitions, use its zero arity to preserve the
submodules' own parameters.

Both forms are covered by positive and negative cases alongside an
ordinary nested module. The [specification](../../agda-oxide/semantics/elab/declarations/applied_modules.agda)
also passes upstream --double-check and the native checker. See the
[Calf replay](../bench/history/2026_12_19_independent_submodules/README.md).
What additional cases share only part of their enclosing telescope?
