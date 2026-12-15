# Infer the interval helper and divisor in Data.Nat.Mod

After the [numeral instance search](1018_lambda_instance.md),
the proof of div-mod-lemma still failed at step1. A local lambda
without a signature had been assigned an ordinary function type
before its use as a path. In a deferred full Cubical where block,
check an untyped explicit lambda against a fresh type. Reuse the
existing postponed lambda obligation, including its lexical scope
and final check. A declared function from I to Nat remains a
function. Wrong endpoints and unsolved local helpers still fail.

This exposed a separate failure in mod-lUnit at line 290. Replacing
the single overloaded zero of `x mod zero = 0` with the constructor
made the rest of the original module check. With two unknown clause
heads, inversion could not determine the divisor.

When ordinary head inspection gives no answer, recognize the
five-argument projection call of a numeral method or one direct alias.
Evaluate the whole call under distinct rigid variables, charging
the checker budget. Only a computed literal contributes a constructor
head. Preserve the unknown result otherwise and exclude rewriting
and operand capture. Inversion still has to match the clause and
compare its reduced result with the other side.

The [specification](../../agda-oxide/semantics/elab/constraints/instances.agda)
checks the inferred divisor. Agda 2.8.0 with double checking and agx
agree on an identity conversion, a conversion mapping zero to one,
and two ambiguous cases. The ambiguous goals remain unsolved.
[Source checks and matched timings](../bench/history/2026_12_13_remainder/README.md)
include the unchanged upstream sources.
