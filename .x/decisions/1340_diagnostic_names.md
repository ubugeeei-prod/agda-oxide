# Name variables in diagnostics as Agda does

The playground lanes found four ways in which Ag2O's messages differed from
those of Agda 2.8.0 ([decision 1296](1296_playground_examples.md),
difference 5). Three of them came from the names that terms are shown
with:

- Two different variables with the same name printed alike, as in
  `A !=< A`. Agda prints `A !=< A₁`.
- A pattern variable was shown under its constructor's binder name: for
  `f (a ∷ b)`, Ag2O printed `x ∷ xs`. Agda prints `a ∷ b`.
- A section was printed with its operator's spelling as a binder name, as
  in `λ •_ → [] • •_`, or with a hidden argument as an operand. The
  partial application `_•_ {Nat} []` printed as `Nat • []`.

## Decision

- [`Context.display`](../../agda-oxide/semantics/elab/scope/context.ml) gives
  the display names of a context oldest first. A later variable with a
  name that an older variable already shows takes the first free
  subscript, as Agda's `chooseName` does. A slot defined as another
  variable shows that variable's name. Other definitions, such as a
  variable that a split refined, are not variables in Agda's context and
  reserve no name. Lookup still uses the written names.
- [`Clauses.name_slots`](../../agda-oxide/semantics/elab/clauses/clauses.ml)
  gives a constructor field the name of the pattern variable that the
  clause writes for it. The pattern variable is a slot defined as that
  field, and values mention the field. Only slots that the split bound
  are renamed, and only their binders, not their lookup names.
- Section binders are named `section`, as Agda names them, in
  [`expression.ml`](../../agda-oxide/semantics/elab/expressions/expression.ml).
- [`Print`](../../agda-oxide/semantics/core/print/print.ml) reads an operator's
  visible arguments from its type, skipping a constructor's parameters
  when a value omits them. An application with fewer visible arguments
  than holes prints by name with those arguments, `_•_ []`, as Agda's
  does. When the type is not a written telescope, or when more arguments
  are given than the operator has holes, the leading extra arguments are
  still taken to be hidden, as before.

Ag2O already reports `NoParseForApplication` cases as "could not parse
this operator application". No section that Agda refuses to parse and that
Ag2O reports as a type error was found. Agda and Ag2O agreed on
`(n *ℕ p +_)` in seventeen variants of fixities and imports, including
renamed builtins.

Prefix applications still show hidden arguments, so Ag2O prints
`P (List Nat → List Nat) (_•_ [])` where Agda prints `P (_•_ [])`.
Hiding them is left open.

## Evidence

Pinned Agda 2.8.0 prints the same text as Ag2O now does for the
shadowed binder (`A !=< A₁`), the pattern variables
(`(a ∷ b) ≡ (a ∷ b)`), the with fixtures (`(just v) != (f x)`) and
`transp (λ j → p j)` (`p i₁ != A of type Set`).
[`expression_test`](../../agda-oxide/semantics/elab/expressions/expression_test.ml)
checks the shadowed binder, the pattern variables, a section and a
partial application against sources that Agda accepts or rejects the
same way.
[`context_test`](../../agda-oxide/semantics/elab/scope/context_test.ml) and
[`print_test`](../../agda-oxide/semantics/core/print/print_test.ml) check the
display names and the partial application.

The owned fixtures changed only in names. 58 hir, AOT, feature and
rejection snapshots were reviewed and accepted: section binders, pattern
names in with-helper telescopes, `line1 i != line2 i` where an empty name
was printed, and a coverage message that now tells two `n`s apart,
`(n) (p) (suc n₁)`, where Agda names the second one `w`. Coverage messages without a
second variable of the same name are unchanged. On 150 Cubical f92da774
files that pass on `main`, the output is identical.
