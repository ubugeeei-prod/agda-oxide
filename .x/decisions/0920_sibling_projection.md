# Select a visible sibling in an eta copattern definition

At f4f89f36 the only incomplete check on Cubical f92da774 was
Data.IterativeSets.Identity. A nested field like
`value n .snd .snd = value n .snd .fst` re-enters itself while
evaluating the entire eta constructor. Increasing the step budget
still reaches the depth limit.

Track the enclosing definitions while checking their field clauses.
For a postfix projection of one of these definitions, apply the
corresponding helper to the original arguments. Require an unsealed
owner, a matching record and a relevant, unsealed helper with a
visible tree. Interleaved clauses still hide incomplete fields.
Restore the enclosing scope on every exit. Keep ordinary projections
elsewhere and leave both budgets unchanged.

Agda 2.8.0 and all four agx evaluators check the original module
and a nested pair. All reject a wrong result by conversion and a
self-reference by termination. The [safe example](../../agda-oxide/semantics/elab/clauses/copatterns.agda)
computes the whole pair at arbitrary inputs. See the
[paired control](../bench/history/2026_12_13_sibling_projection/README.md).
Prefix applications remain on their existing path.
