# Keep family calls in copattern and pattern-lambda signatures

`Cubical/Categories/DistLatticeSheaf/Base.agda` (Cubical f92da774) stopped
at 245:15 with "unsolved metavariable: this implicit argument cannot be
inferred", in

```agda
snd (P→L (isTerminalF0 , _) ℕ.zero α c cc) _ =
  Σ≡Prop (isPropIsConeMor _ _) (isTerminalF0 c .snd _)
```

The file uses `--lossy-unification`. Without that option pinned Agda
2.8.0 rejects the clause the same way. Under it Agda compares
`isConeMor ?cc1 ?cc2 x` with `isConeMor cc cc0 x` argument by argument, so
the implicit objects of the cone types are solved. Unfolding the call
instead solves the cones through their fields and leaves the objects open.

A standalone reduction needs no Cubical modules:

```agda
{-# OPTIONS --lossy-unification #-}
isMor : {c1 c2 : H} (cc1 : Cone c1) (cc2 : Cone c2) → H → Set
isMor cc1 cc2 f = (v : V) → op f (out cc2 v) ≡ out cc1 v
P : (c c0 : H) (cc : Cone c) (cc0 : Cone c0) → Nat →
    Box (Σ H (λ f → isMor cc cc0 f))
item (P c c0 cc cc0 n) = use (lemma _ _)
```

Ag2O accepted the same body as `record { item = use (lemma _ _) }`. It
rejected the copattern clause, because the copattern auxiliary's type was
read back with `Session.quote`. Readback unfolds the call under the
family's binder, so the field type no longer contained `isMor` for
lossy inference to compare. The Cubical clause is a copattern clause of a
definition whose other clause splits first. The checker then checks the
copatterns through a pattern lambda, whose helper signature was read back
the same way.

## Decision

The auxiliary function of each copattern field in
[`copatterns.ml`](../../agda-oxide/semantics/elab/clauses/copatterns.ml) and the
helper function of a pattern lambda in
[`declarations.ml`](../../agda-oxide/semantics/elab/declarations/declarations.ml)
are now read back with `Core.quote_signature`. Split signatures and
with-helper telescopes already use it. Without `--lossy-unification` it is
the ordinary readback, so only files that enable the option change.

## Evidence

[`copatterns_test`](../../agda-oxide/semantics/elab/clauses/copatterns_test.ml)
accepts the reduction under `--lossy-unification`, both as a copattern
clause and below a split, and rejects both without the option. Pinned Agda
2.8.0 gives the same four verdicts. The Cubical reductions with
categories and cones are accepted too. The elab, core and check suites
and the owned fixtures pass. On the 150-file Cubical sample and the 15
passing Cubical files that use `--lossy-unification`, the output is
identical.

## Open questions

With this change `DistLatticeSheaf/Base.agda` gets past 245:15 but
exhausts the checking budget, even with `--max-steps 4000000000`. `main`
exhausts it in the same way when that clause names the cones explicitly,
`isPropIsConeMor cc (F-cone F (⋁Cone L α))`, so the next blocker is
independent of this change. Which later definition consumes the budget is
open.
