# Infer the arguments of an operation from its laws

At `ff0fa3d9`, `Cubical.Categories.Constructions.BinProduct` stopped
at 25:22. Its composition field leaves the arguments of both component
operations implicit. The identity laws in subsequent fields determine
them.

Extend [projected path inference](0862_projected_path_inference.md)
to ordinary fields given in telescope order without interleaving.
The enclosing declaration owns the metavariables of every helper.
Keep the helper checks for reordered and interleaved fields while
the clauses they cannot use are still hidden. Agda 2.8.0 rejects
both ordering controls in the copattern tests.

The resulting constraints include `?m p (f .op (x .a) , g .op (x .b))
= p .a`. Invert only the unique bare occurrence of the projected input
beside other variables and one complete eta record of independent
observations. Require an eta projection with a relevant field.
Assignment happens only after the entire spine passes these checks.
Ordinary solution typing then determines the middle object of the
composition. Retry still checks all equations, including conflicting
laws. A repeated or missing input cannot justify the assignment.

Agda 2.8.0 and all four agx evaluators accept the two projection
directions and reject a wrong projection, two incompatible laws,
a repeated input and an unconstrained operation. The safe
`LaterLaw.computes` proof checks the inferred function at arbitrary
inputs. The proof and reduced cases use Agda double checking.
Both `Categories.Constructions.BinProduct` and
`Categories.Displayed.BinProduct` pass ordinary Agda checking on
the pin. Adding double checking there stops earlier in the imported
`Foundations.Prelude` at 588:39. See the
[paired controls](../bench/history/2026_12_13_copattern_laws/README.md).
