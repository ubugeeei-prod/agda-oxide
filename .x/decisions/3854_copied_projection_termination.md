# Open a copied projection before reading termination calls

In `Categories.Diagram.End.Fubini` a record holds a nested record and the
module `module dinatural = DinaturalTransformation dinatural`. A copattern
definition `ρ` reads `ρ .dinatural.α p` while it defines
`ρ .dinatural .commute`. The first name is the module's copy of the field
`α`, a function over the outer record. The termination checker did not see a
projection there. It read a call of `ρ` with no field and rejected the
definition. Agda 2.8.0 opens the copies of a section first and accepts it.

The view of a term now opens such a copy when its body only projects one of
the copy's own parameters. The call then names both fields, like
`ρ .dinatural .α p`. Sealed definitions, builtins and copies with any other
body keep the earlier reading.

The tests cover another field of the same record, the same field at a smaller
argument, a field that reads itself through its copy and two fields that read
each other. Agda 2.8.0 accepts the first two and rejects the last two, and so
does ag2o. The specification states that the copied projection computes to the
function of the nested field.

This removes the false rejection only. `Fubini.agda` still exceeds the default
step budget, so the coverage count does not change.
