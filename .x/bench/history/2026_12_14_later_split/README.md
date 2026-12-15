# Text.Lex and Term.Lex

[Decision 1264](../../../decisions/1264_later_split.md) · [Additions](additions.txt) · [Differential checks](cases.tsv) · [Measurements](samples.tsv)

Both files failed at `Text/Lex.agda:37:32` on `84dbc21c`. The first
change reached line 44, where a local predicate and a delimiter have
the same spelling. With both changes the following files check in
reference, cached, native and projection modes at the default limits,
with no diagnostics. Counts are relative to the [cart-cube inventory](../2026_12_14_cart_cube/current.txt).

| Pinned project | Module | Definitions | Checked |
| --- | --- | ---: | ---: |
| [agda-prelude](https://github.com/UlfNorell/agda-prelude/tree/4230566d3ae229b6a00258587651ac7bfd38d088) | Text.Lex | 42 | 78 / 139 |
| [Club](https://github.com/InitialTypes/Club/tree/0768c862be0de7cb9db542becca6cd839993c8e7) | Term.Lex | 18 | 25 / 75 |

Use `F=.x/fixtures/git`, `P=$F/agda_prelude/src` and `C=$F/club/lectures`.
Run each row with `ag2o check --jobs 1 --diagnostics compact --eval-mode MODE`
followed by its arguments.

```text
--include "$P" "$P/Text/Lex.agda"
--include "$C/logical-relation/src" --include "$C/parametricity/src" --include "$C/stlc-ccc/src" --include "$C" --include "$F/standard_library/src" --include "$F/cubical" --include "$P" "$C/stlc-typechecker/Term/Lex.agda"
```

Agda 2.8.0 accepted both with
`agda --no-libraries --double-check --ignore-interfaces -i ap -i stlc stlc/Term/Lex.agda`
on copies of `$P` and `$C/stlc-typechecker` named `ap` and `stlc`.
Club's `Term.Parse` still fails in `Tactic/Deriving/Eq.agda:87:3` on
`TERMINATING`. It is excluded from the additions.

## Reduced cases

The [lambda tests](../../../../agda-oxide/semantics/elab/expressions/expression_test.ml)
and [operator tests](../../../../agda-oxide/semantics/elab/notations/operators_test.ml)
exercise the examples under `--safe --without-K`. All four evaluation
modes agree with Agda's success or rejection on 15 examples. Four pass,
including reduction of the fold and the conditional by reflexivity.
The other eleven fail. Each reduction also fails with zero as the wrong
result. The nested conditional in WithBoth uses four occurrences of
`then`. The TooMany case exceeds the four-token limit and Agda reports
ambiguity. WrongDomain uses a list of naturals and Agda reports a
constructor in the wrong datatype, while the checker reports missing
coverage. The table records exit codes and the checker's diagnostics.

## Equal-output control

Both builds use the same Apple M2 Max, OxCaml 5.4.0+ox, CLI dependencies
from `84dbc21c` with the concurrent JIT change, and the same
[allocation probe](../2026_12_14_distinct_heads/README.md#equal-output-measurements).
Compile `operators.ml` and `expression.ml` with `-O3 -opaque -zero-alloc-check all`.
The baseline also contains the unused `add_tails` helper to share the
inferred interface with the candidate. The only behavioral differences
are the two elaboration changes.

Start `control.agda` with the following header.

```agda
{-# OPTIONS --safe --without-K #-}
module control where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
fold : ∀ {A B : Set} → (B → A → B) → B → List A → B
fold f z [] = z
fold f z (x ∷ xs) = fold f (f z x) xs

Pair : Set
Pair = Σ Nat (λ _ → Bool)

infix 0 if_then_else_
if_then_else_ : Bool → Nat → Nat → Nat
if true then x else y = x
if false then x else y = y
```

Append this block for each suffix `N` from 0 through 159, using the
explicit element type and an unambiguous predicate so both builds can
finish the same checks.

```agda
computeN : List Pair → Nat
computeN xs = run xs
  where run = fold {A = Pair} (λ { n (d , _) → d }) zero
chooseN : (Nat → Bool) → Nat → Nat
chooseN p x = if p x then x else zero
```

Agda double checked the control. Warm up each build, then run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact` with
eight copies of `control.agda`, repeating the order before, after,
after, before four times. Each process reported 643 definitions eight
times with identical output.

| Median of eight | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.195 | 0.185 |
| User seconds | 0.115 | 0.110 |
| Allocated bytes | 160,648,416 | 160,976,096 |
| Peak RSS bytes | 27,713,536 | 27,631,616 |
| Retired instructions | 1,544,824,977.5 | 1,551,868,571.5 |

Allocation rose by 0.20% and instructions by 0.46%. The elapsed times
overlap across samples and do not establish a speedup.

| Input | SHA-256 |
| --- | --- |
| Text.Lex | `95669fe3038f9097a4f04803f695c4fa6f8b307919a35a81b653558a376cbfd4` |
| Term.Lex | `a650f7cfac41d1bfccd2c7f9a4f5e89af6122bf330ec14f7a039748acd6726cc` |
| Control | `2d125bec558eec02dec474bfa2d4090296cc24e2f71ca45eab2e7ae10634c023` |
| Paired baseline | `b2ab45f54073a37162392b4928c733e6456f6ba825c66709f729455564959598` |
| Paired candidate | `49f768c4fba0a734c41748337f1c07d34879ab627443f6a3416e2805e3561667` |
| Differential baseline | `d5fee3ae1d0c82594341c9b812e6f7e2118949f454432698bb8fb7b8693bd3d7` |
| Differential candidate | `a074ca46a608abe9b6d038fde5d31917c46ed6805a891ec94f726c9df48b3207` |
