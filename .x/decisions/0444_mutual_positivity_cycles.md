# Mutual positivity rejects a bad occurrence on a cycle

`Positivity.check` checks each definition of a mutual block in turn. It
examines occurrences of the definition itself and of definitions not yet
marked as defined. Once D is defined, an occurrence of D in E is invisible
while E is checked. So agx accepts this block at this commit, though E
occurs in itself to the left of an arrow through D and pinned Agda
rejects it:

```agda
data D where d : E → D
data E where e : (D → ⊥) → E
```

The positivity lane owns the fix. This record states the rule the fix
should meet.

[`positivity.agda`](../../agda-oxide/semantics/elab/datatypes/positivity.agda),
module `Mutual`, models the block as an occurrence graph. An edge a → b
labelled o (⊕ or ⊖) says that b occurs in a field of a. A walk composes
its labels with the existing `_∙_`. It proves:

- `bad-cycle`, `cycle-bad`: a closed walk labelled ⊖ exists exactly when
  a ⊖ edge lies on a cycle, that is, when its target reaches its source.
  A checker may therefore compute strongly connected components and reject
  exactly the ⊖ edges inside one, independent of the order in which the
  definitions are checked.
- `all-positive`: a block with no ⊖ edge among its members has no bad
  cycle. This is the conservative rule of treating every member as the
  target while checking each definition.

Module `Example` restates the block above. `e-in-e` is its closed walk
labelled ⊖. `in-order` models the order-dependent check. `missed` shows
that it accepts the block when D is checked first, and `caught` shows that
it rejects the block when E is checked first.

The model omits parameters and their `info.positive` flags, indices,
records, and how edges are read off constructor types. That strict
positivity makes datatypes well-founded is assumed, as before. This is a
specification proof about the model. It is not a proof about
`positivity.ml`. A conformance case for the block above belongs with the
positivity fix, because it fails at this commit.
