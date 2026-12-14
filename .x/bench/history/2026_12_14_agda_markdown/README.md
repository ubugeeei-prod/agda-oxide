# Agda libraries under `lib/agda`: Markdown and SSG

[Decision 1328](../../../decisions/1328_agda_libraries.md) ·
[Markdown library](../../../../lib/agda/markdown/README.md) ·
[Timings](times.json)

Every module of every library under `lib/agda` is checked by pinned Agda
2.8.0 in `verify proofs` and by `ag2o check --safe` in all four evaluation
modes through the generated `@@self` rules. At this revision that is
**55 / 55** modules in eight libraries (`markdown` 14, `prelude` 11, `ui`
14, `router` 3, `signals` 4, `styles` 3, `validation` 3, `ffi_js` 3). The
foreign `ffi_js` library is checked without `--safe`, as decision 1328
admits for `ffi_*` libraries. No module is excluded and none is a known
gap. The timings below were taken at 49 modules.

## Check times

Apple M5 Pro, shared machine at a load average of about 45, median of three
runs, wall-clock seconds including startup. Ag2O runs one invocation per mode
over all modules of the library, as the `@@self` rule does. Agda checks one
root that imports every module of the library, with `--ignore-interfaces`.

| Library | Modules | Agda 2.8.0 | ag2o reference | cached | native | projection |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `prelude` | 11 | 4.22 | 0.05 | 0.05 | 0.04 | 0.05 |
| `markdown` | 14 | 25.71 | 4.41 | 3.35 | 6.68 | 7.31 |
| `signals` | 3 | 14.16 | 0.16 | 0.10 | 0.10 | 0.08 |

Most of the Markdown time is evaluation: `conformance` (23 Markdown to HTML
cases), `site_cases` (a two-page site with its full HTML) and the bounded
position case. Alone with its imports, `conformance.agda` takes 5.4 s in the
reference mode and `block.agda` 2.8 s.

## Checker gaps found

None of these is excluded from coverage: each has a workaround in the library
and a reproduction here.

### Projection mode evaluates both arms of `if_then_else_`

`--eval-mode projection` exhausts the step budget where the reference mode
needs microseconds. The selected clause of `if_then_else_` returns one of
its arguments, and both arguments are evaluated, so a recursion in both arms
is exponential:

```agda
{-# OPTIONS --safe --without-K #-}
module both_branches where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

walk : Nat → Nat
walk zero = zero
walk (suc n) = if true then suc (walk n) else walk n

test : walk 30 ≡ 30
test = refl
```

The reference mode checks this in 0.03 s; projection mode exhausts the
default budget after 12 s. With the first, `if`-based parser, rendering
`"a" × k` as a paragraph took 0.33, 0.31, 0.47, 1.37 and 21.2 s in projection
mode for k = 1 … 5 and exhausted the budget at k = 6, while the reference
mode stayed at 0.3–0.5 s. The parsers now branch by pattern matching (`with`
or a helper on a `Bool`), and the same branches passed as thunks
(`Bool → (⊤ → A) → (⊤ → A) → A`) also check quickly in projection mode.

### A reflexive equation after a `with` match

Ag2O rejects this pattern lambda, which Agda 2.8.0 accepts:

```agda
{-# OPTIONS --safe --without-K #-}
module cons_refl where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

data ⊥ : Set where

data Dec (A : Set) : Set where
  yes : A → Dec A
  no : (A → ⊥) → Dec A

lists : {A : Set} → ((x y : A) → Dec (x ≡ y)) → (xs ys : List A) → Dec (xs ≡ ys)
lists eq [] [] = yes refl
lists eq [] (d ∷ ds) = no (λ ())
lists eq (c ∷ cs) [] = no (λ ())
lists eq (c ∷ cs) (d ∷ ds) with eq c d | lists eq cs ds
... | yes refl | yes refl = yes refl
... | no ¬p | _ = no (λ { refl → ¬p refl })
... | yes p | no ¬q = no (λ { refl → ¬q refl })
```

`error · typing: cannot decide whether the constructor refl applies: cannot
eliminate the reflexive equation x = x without K` at the last clause. The
same lambda outside a `with` is accepted. `prelude.string` uses a separate
`tail-injective` lemma instead.

### `syntax` with two `_` binders

`syntax select b (λ _ → x) (λ _ → y) = when b then x else y` is accepted by
Agda 2.8.0 and rejected by Ag2O with "this name is used for two holes".
Named binders are not a workaround, because Agda requires every bound name
to occur in the notation.

### Compiled code builds proof terms

`ag2o build --target js` keeps proofs and implicit arguments. A parse
whose located characters carried `offset < n` proofs, built by lemmas from
the invariant `offset + length rest ≤ n`, spent most of 55 s in
`prelude.list.length`, `≤-trans` and `m≤m+n` for a 7 KB page. Delaying both
behind `⊤ →` brought it to 2.4 s.

### An as-pattern that shadows a constructor

Ag2O accepts this module; Agda 2.8.0 warns that the name bound by the
as-pattern is ignored because `a` is a constructor, then rejects the body,
which refers to that constructor (`Tag !=< List Nat`). Ag2O binds the name
instead, so it accepts a program Agda rejects.

```agda
{-# OPTIONS --safe --without-K #-}
module as_shadow where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)

data Tag : Set where
  a : Tag

first : List Nat → List Nat
first [] = []
first a@(_ ∷ _) = a
```

`markdown.site` met this through the `a` tag of `markdown.html`; it now
names the pattern differently.

### `depend:` is not resolved

Ag2O applies the `include:` and `flags:` of the library file that owns a
module but ignores `depend:`. The generated rules pass `--include` for every
transitive dependency.

### Termination is more permissive than Agda's

Ag2O accepted this structurally terminating cell splitter, which Agda 2.8.0
rejects because the recursive call in the `where` helper rebuilds the list:

```agda
split acc (y ∷ rest@(z ∷ ys)) = cut (is '\\' y ∧ is '|' z) (is '|' y)
  where
  cut : Bool → Bool → List (List L)
  cut true _ = split (z ∷ acc) ys
  cut false true = reverse acc ∷ split [] rest
  cut false false = split (y ∷ acc) rest
```

The library uses a top-level helper with `Bool` arguments, which both accept.
The difference is not a soundness problem here, since the function
terminates, but the two checkers disagree on the same source.

## Reproduce

```sh
dune build --root . --profile release agda-oxide/bin/ag2o.exe
ag2o=_build/default/agda-oxide/bin/ag2o.exe
for mode in reference cached native projection; do
  $ag2o check --safe --include lib/agda/prelude --eval-mode $mode \
    lib/agda/markdown/markdown/*.agda
done
```

For Agda, write a root module that imports every module and check it with
`agda --no-libraries --ignore-interfaces -i lib/agda/markdown -i
lib/agda/prelude -i <root directory> <root>`.
