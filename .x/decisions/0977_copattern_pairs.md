# Select generated copattern fields through a chain

The checked invIsEq and secIsEq bodies in Cubical.Foundations.Equiv
project a proof, apply it and project the first pair, then one of its
fields. In Isomorphism the two intermediate eta constructors apply both
auxiliaries to exactly the enclosing binders. Only one leaf, g or s,
is observed. The producer can describe that property without matching
any library name.

Record the source tree, record owner, arity and two helper ids when
the elaborator installs an eager binary eta body with two relevant
fields and 1–32 binders. Leave lazy copatterns, paths and partial
definitions on the ordinary path. In cached and native evaluation,
when a projected function is applied and immediately projected once
or twice, require the original tree, a saturated application spine,
a visible eta record, matching projections and visible helper trees.
Disable selection under rewriting and operand capture. On a second
miss, project the result of the first selected auxiliary. Preserve
the argument order, body steps and depth of the selected path. The
ordinary whole-record result remains available.

The [EtaFields model](../../agda-oxide/semantics/core/eval/eval.agda) allows
a dependent second component and a further observation of either field.
It assumes both helpers denote values. It does not prove tree recognition
or implementation refinement. [Executable tests](../../agda-oxide/semantics/core/eval/eval_test.ml)
compare modes, field identities, withheld helpers, replaced trees,
saturation, argument order and exhaustion. The [measurements](../bench/history/2026_12_13_cubical_demand/README.md#projection-chains)
include the four experiments together, timing regressions, a repeated
standard library control and all four evaluators. Whether more than two
fields or additional eliminations warrant their own plans remains open.
