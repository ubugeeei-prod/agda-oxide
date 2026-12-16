# Compose record fields over the record's own filler

In Cubical's `HITs.KleinBottle.Properties`, `windingKlein (line1 ∙ line2)`
stopped at `fro (hcomp …) .snd`. Here `fro : KleinBottle → Σ S¹ invS¹Loop`.
The split case composed the image of a first-field projection. It
returned nothing for the second field, whose type depends on the first.
A projection of `hcomp` at a record type also handled only a
universe-valued parameter field.

Agda 2.8.0 defines record composition in `defineHCompForFields`
(`TypeChecking/Rules/Data.hs`). Each field `f` of a record `R δ` is

```text
hcompR φ u u₀ .f = comp (λ i → Φ_f[fields ↦ hfillR i]) φ (λ i o → u i o .f) (u₀ .f)
hfillR i         = hcompR (φ ∨ ~ i) (λ j → [φ ↦ u (i ∧ j), ~ i ↦ u₀]) u₀
```

with `comp` unfolded to `hcomp` and two forward transports. A field whose
type is a parameter therefore composes along a constant line. Agda does
not reduce a transport along a constant line of a neutral type. Writing
the base or walls without those transports would accept equalities that
Agda rejects.

[`Eval_compositions`](../../agda-oxide/semantics/core/eval/eval_compositions.ml)
now builds these terms for an eta record. It handles any field typed by
a parameter and the second field of a two-field record whose type is a
family applied to the first. The family's universe level comes from the
record telescope. The filler is the record composition itself, projected
at the first field by the ordinary projection path. A universe-valued
parameter field keeps the existing transport-free form because transport
along a constant line of universes is the identity. The split case in
[`Eval_faces`](../../agda-oxide/semantics/core/eval/eval_faces.ml) now
composes the whole pair for a dependent second field and then projects it.
The code moved out of `eval_fields.ml` to keep both files under the line
limit.

The [Agda specification](../../agda-oxide/semantics/core/eval/eval_compositions.agda)
proves the filler's boundary laws in a model with a Boolean face. At i0
the filler is the base whether or not φ holds, at i1 on φ it is the
wall's endpoint, and the union's two walls agree where both faces hold.
Agda 2.8.0 and the checker accept it in all four evaluation modes.

The [source cases](../../agda-oxide/semantics/elab/driver/elab_kan_primitives_test.ml)
were checked against Agda 2.8.0 with `--no-default-libraries`. Agda and
the new checker both accept projecting a closed pair composition and a
mapped higher inductive split. Both reject a wrong boolean. For a neutral
`A`, both accept the transported first field and reject the
transport-free form. The previous build rejected all five cases.

`KleinBottle.Properties` still fails at 205:5. The next stuck term is
a composition in, and a transport along, a line of `hcomp {Set}` types
(Agda's `doHCompUKanOp`). [`Eval_glue`](../../agda-oxide/semantics/core/eval/eval_glue.ml)
covers only an endpoint-only system with empty uniform extent. Should the
general HCompU and Glue Kan operations share one implementation, as
Agda's comment in `HCompU.hs` suggests?
