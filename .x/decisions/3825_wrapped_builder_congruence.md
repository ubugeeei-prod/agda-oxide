# Compare dependent arguments before expanding a wrapped builder

The dinaturality proof in Diagram.End.Fubini compares a solved argument
naming a wrapper with a direct application of the underlying record
builder. The wrapper can supply hidden arguments that depend on earlier
inputs. Compare the complete application, preserving the order of these
dependencies.

The [model](../../agda-oxide/semantics/core/unify/unify_projected_calls.agda)
uses a dependent telescope. Transport each tail along the preceding head
equality. Induction gives equality of the arguments. Given the wrapper
equation, congruence now gives equality of the two results without any
injectivity premise.

Agda 2.8.0 accepted the safe specification with double checking. All four
evaluators checked 18 definitions at cab92b4b3. Recognizing a complete
clause, obtaining its actual arguments and detecting comparisons that
need a solving pass remain implementation obligations.
