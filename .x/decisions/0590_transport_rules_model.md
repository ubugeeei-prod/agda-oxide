# Transport rules in a model

The cubical lane reduces `transp A φ a` in `eval.ml`'s `transport` (its
own record is [0607](0607_transport.md)). This record proves its side
condition and its function rule in a model, before the code is on `main`.
It also pins pinned Agda 2.8.0's verdicts on the constant-line rule. The
equations come from the cubical lane's description of its implementation:

1. When φ is i1, the result is `a`.
2. On a constant line `λ _ → T`, the result is `a` when T is a universe,
   a datatype without parameters or indices, a record without parameters
   or fields, `Level`, `Char`, `String`, or `Word64`.
3. At a function type, `transp (λ i → (x : A i) → B i x) φ f u` is
   `transp (λ i → B i (v i)) φ (f (v i0))`, where
   `v i = transp (λ j → A (i ∨ ~ j)) (φ ∨ i) u`, and `v i = u` when the
   domain is the interval.

`expression.ml` checks the side condition at each source `transp`. It takes
the disjunctive normal form of φ and drops contradictory conjunctions. For
each remaining conjunction, it sends the conjunction's variables to their
endpoints and requires `A r` to be convertible with `A i0` for a fresh `r`.

## What is proved

[`eval.agda`](../../agda-oxide/semantics/core/eval/eval.agda), beside
`eval.ml`, has the following:

- `TransportSide.checked-constant`: the check above implies that A is
  constant at every point of the context where φ holds. Points are those
  of `FaceSystems`: each variable is at an endpoint or inside. The proof
  uses `FaceClauses.dnf-complete`, which finds a conjunction that holds at
  the point. `sat-consistent` shows that conjunction is not one of the
  dropped ones, and `sat-refine` shows that refining by it leaves the point
  unchanged. So a `transp` that the check accepts is constant wherever φ
  holds, even after a substitution sends more variables to endpoints. That
  is what rule (1) needs to return `a` at the type `A i1`.
- `TransportFunction` takes a transport `tr` along a family over the three
  positions of an interval variable. Rule (1) for `tr` is a hypothesis: on
  the face, `tr` returns its argument cast along the side condition. In
  this model:
  - `inner`: v's transport satisfies its side condition on `φ ∨ i`. On φ
    this follows from A's side condition. At `i = i1`, the line
    `A (i1 ∨ ~ j)` is `A i1` throughout.
  - `v` has type `A i` at every position, using `i ∨ ~ i1 = i` and
    `i ∨ ~ i0 = i1`. `v-end` gives `v i1 = u` by rule (1), so the result
    has type `B i1 u`. `v-start-face` and `v-start-line` show that `v i0`
    transports along `λ j → A (~ j)` with face φ, which gives f's argument
    type.
  - `pi-rule` defines rule (3) at these types. The outer side condition,
    that `λ i → B i (v i)` is constant on φ, is a hypothesis. Off the face
    it is empty (`off-face`).
  - `pi-on-face`: on the face, A is the constant line, as the check's
    judgmental equality makes it. Rule (3) then returns `f u`, which is
    what rule (1) returns for the function. This is the overlap that a
    later substitution of i1 for φ reaches after rule (3) has fired.
  - `pi-constant`: if rule (2) holds for T and S, rule (3) returns `f u` on
    the line `λ _ → T → S` for any φ. agx does not apply rule (2) to
    function types, so this shows only that doing so would agree.

No equation failed in the model.

## What Agda checks

Pinned Agda 2.8.0 accepts `λ _ → x` as a proof of
`transp (λ _ → T) φ x ≡ x` for a variable φ and a variable x when T is
`Nat`, `Bool`, an empty data type, `⊤`, a record without fields, `Char`,
`String`, `Word64`, `Level`, `Set`, or `Set₁`. It rejects the proof for
`List Nat` with `UnequalTerms`. Rule (2) and its parameter exclusion agree
with this.

Agda also reduces the universe line when its level varies. Under a module
parameter `p : lsuc lzero ≡ lzero`, it accepts
`U = transp (λ i → Set (p i)) i0 Set` at type `Set` and checks
`inU : Set → U` with `inU A = A`. Rule (2) gives `a` for any universe line,
so agx should agree. This is `Set : Set` under an unprovable hypothesis,
and Agda shows it too.

## Scope and open questions

These are specification proofs about a model. They are not about
`eval.ml`, and they are not conformance tests. The model:

- interprets faces at points with endpoints and an inside position. It
  does not model the free De Morgan algebra, or φ atoms that are not
  variables, which the implementation ignores. Ignoring a literal checks
  more points, which can only refuse more lines;
- has propositional equality of types. It uses a literally constant line
  where the implementation has a judgmental equality on the face;
- treats `tr` as a parameter that satisfies rule (1), and rule (2) where a
  lemma assumes it. It does not construct a transport for any type;
- has no universe levels. The implementation gives v's inner transport the
  level of the whole function type, not of A. Agda accepts
  `transp (λ i → A i → B) i0 f u ≡ transp (λ _ → B) i0 (f (transp (λ j → A (~ j)) i0 u))`
  by `refl` with `A : I → Set` and `B : Set₁`, where the inner transport
  is at `A`'s level. When `transport` lands, this case and the
  constant-line cases above should become conformance tests. A wrong
  level would make agx refuse a proof that Agda accepts.
