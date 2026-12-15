# Check omitted pattern synonym arguments against paths

In Cubical.HITs.Modulo.Base, `step n` omits the interval argument of a
pattern synonym. The enclosing type is a path. The checker previously
only introduced missing arguments against function types.

Use the same local variable and argument checker as for a function.
For a path, bind the interval, check the expanded term in the family
at that variable and call the existing path lambda boundary check
before returning the lambda. Keep the rule that inference without an
expected type requires all explicit arguments.

Agda 2.8.0 and all four agx evaluators accepted the original six
definitions. Agda's additional `--double-check` stopped in the dependency
Cubical.Foundations.Prelude at 588 with `ShouldBePath`.
On the [reduced cases](../../agda-oxide/semantics/elab/notations/synonym_terms_test.ml),
Agda double-checked both partial applications. Both checkers rejected
a wrong left endpoint and a wrong right endpoint independently.

[Paired measurements](../bench/history/2026_12_13_synonym_paths/README.md)
use a written interval lambda for equal work.
