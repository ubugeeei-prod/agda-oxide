# Expand a pruned index once its type becomes unit

In standard library v2.4, `Data.Star.Environment` uses
`vz : ∀ {Γ σ} → Γ ▻ σ ∋ σ`. Inferring the type of Γ removes local
variables from the implicit middle index of `_▻_`. The replacement has
the original metavariable's birth. When its type later becomes ⊤,
the obligation still names the original, so the old identity check
missed the replacement. Annotating Γ with Ctxt or writing `{j = tt}`
worked even before the fix.

Let that original obligation trigger the usual eta expansion when
the replacement has the original birth and the type is a defined
eta record with no fields. Its constructor needs no field solutions in
the smaller scope. Preserve the exclusions for generalized variables.
Supporting records whose fields need their own obligations after pruning
remains open.

Agda 2.8.0 double-checked the unmodified module. All four agx evaluators
checked its seven definitions. Both checkers infer the index of a
fieldless eta record and accept a Boolean index supplied by an annotation.
Both reject an undetermined Boolean, a record with a Boolean field, a
record without eta and a one-constructor datatype.

[Paired measurements](../bench/history/2026_12_13_pruned_units/README.md)
cover the pointer dependency.
