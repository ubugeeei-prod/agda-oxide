# Follow a match blocked by a sealed function

The [equality argument at line 147](https://github.com/graded-type-theory/graded-type-theory/blob/fbe73619ae020bee2ca5caabf97903d1eef5df7d/Definition/Typed/Properties/Admissible/Quotient/Primitive.agda#L147)
passes an overloaded constructor to dependent application. Its return
family is unknown. The other operand uses substitution, whose match
on an equality proof cannot reduce across an opaque boundary.

[Decision 1408](1408_substitution_conversion.md) admitted a sealed
call as a neutral argument for pruning. The evaluator also propagates
the identity of the blocking function through a match. Consult that
identity when deciding whether a clause application is neutral and
when looking for rigid variables inside it. Require a sealed function
with no available clauses or builtin. Retain the guards on operand
capture and rewriting. A forward declaration may still acquire
clauses and a metavariable may still be solved.

This lets the family drop the argument when it retains a variable
absent from the result. The original equation is still checked.
Neither constructor priority nor the meaning of the application
operator changes. A constructor argument that can be matched does
not justify this pruning.

[Checks and measurements](../bench/history/2026_12_15_sealed_matches/README.md)
include the ambiguous and incompatible controls. A general refinement
proof for pruning under sealed definitions remains open.
