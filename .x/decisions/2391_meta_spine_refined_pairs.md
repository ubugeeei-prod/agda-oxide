# Give new metas the free projection of a twice refined pair

## Context

After [decision 2387](2387_projected_constructor_refinement.md), the split in
graded-type-theory's `Definition/LogicalRelation/Properties/Escape.agda`
refines the bound tail of a pattern to `(rflₙ , (rflₙ , p.snd.snd))`.
Agda's unifier would replace `p` by fresh pattern variables there. Ag2O
keeps the slot and its refined value, and a new metavariable received that
value as an argument. The argument is no pattern, so every implicit argument
inferred in the branch stayed unsolved. The first one was a module parameter
of `≅-conv` at line 173.

`Context.applied_meta` already passes `p.snd` instead of `(c , p.snd)` when a
split fixes the first field of a pair.

## Decision

When both first fields of a nested eta pair are a constructor or a literal
and the remaining field is `p.snd.snd` of the slot itself, a new
metavariable receives `p.snd.snd`. Pattern inversion already handles a
projection of a projection as a variable of its own. The pairs must be eta
records with two relevant fields, without capture or active rewrite rules.

## Evidence

`indices_test.ml` has the case "should infer implicits after a split fixes
two fields of a nested pair". Without this change it reports the same
unsolved implicit as `Escape.agda`; Agda 2.8.0 accepts it. With both
changes `Escape.agda` checks its 2,024 definitions.
