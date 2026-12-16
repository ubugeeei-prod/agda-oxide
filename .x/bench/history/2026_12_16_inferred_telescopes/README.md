# Unapplied binders returned by inferType

## Tactic.Eta

Checked `standard_library_meta/Tactic/Eta.agda` at
`e0a5dd0fb46df9d056b1fe1296afec14e222a8ff`. Its SHA-256 is
`fc122db1a233708d0c84222bd8a2af1fbaf3c9c935dfbabbb4ad87967abdea94`.
The three include roots in order were `standard_library_meta`,
`standard_library/src` at `2a5a0dec0a3cb5c87468ce101388a513d39dbf10`
and `standard_library_classes` at
`a21d7b5ed8326cbe2f10ac13bd3c6cbee12d2caf`.

Agda 2.8.0 accepted the unchanged source with
`--no-default-libraries` and a library file listing the standard
library and classes. Ag2O `06bdeb2e` withheld the signature at 53:9.
[Independent signature tails](../../../decisions/2206_inferred_telescopes.md)
let the macro inspect the remaining hidden binders. Each fresh
`ag2o check --jobs 1 --diagnostics compact` process used default
limits, the three `--include` roots and one `--eval-mode`.

| Mode | Definitions | Wall s | User s | Peak RSS bytes |
| --- | ---: | ---: | ---: | ---: |
| reference | 13 | 5.46 | 5.35 | 336592896 |
| cached | 13 | 5.38 | 5.27 | 338362368 |
| native | 13 | 5.40 | 5.28 | 338575360 |
| projection | 13 | 5.53 | 5.40 | 336920576 |

## Controls

All modes and Agda with `--no-libraries --double-check` accepted
`reflection_queries.agda` and a reduced case testing an unapplied
definition, an inferred implicit parameter before an explicit one and a
visible binder. They rejected a false equality, a claim that a visible
binder was hidden, an alias with the wrong name and an ill-typed
argument. Agda accepted the dependent case
`(A : Set) → {n : A} → Set` applied to an alias. Ag2O still refuses
inspection of that substituted binder. The metaprograms, quotation
and elaboration native suites passed 231 cases. The lint alias passed.

## Equal output and added cost

[Three ABBA cycles](samples.tsv) compare `06bdeb2e` with `09e72c7a`
on a shared Apple M2 Max using OxCaml 5.4.0+ox and Darwin
`/usr/bin/time -lp`. Both builds checked 5,004 definitions with
identical compact output in reference mode using one job. This control
deliberately normalises the inferred type so that both implementations
can inspect its hidden binder. The candidate also constructs the
unreduced reflection. Median retired instructions rose 1.98% from
5.581 to 5.692 billion. Median user time rose from 0.480 to 0.490 s,
wall time from 0.485 to 0.500 s and peak RSS from 40,067,072 to
43,057,152 bytes. This is a compatibility change with a measured cost.

To reproduce `eta_cost.agda`, append 5,000 consecutive pairs of lines
`answerN : Nat` and `answerN = probe (family zero)` to this prefix,
replacing N by decimal integers from 0 through 4999. Use LF after every
line. The SHA-256 is
`d536ee2015dccd610544732b13b2334d4f50d8a0b49e16790d63b666400f0cac`.

```agda
module eta_cost where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection using
  (Term; TC; pi; arg; arg-info; hidden; bindTC; inferType; normalise; unify; typeError)
open import Agda.Builtin.List using ([])

Index = Nat
family : {A : Set} → A → {n : Index} → Set
family _ {n} = Nat

inspect : Term → Term → TC ⊤
inspect (pi (arg (arg-info hidden _) _) _) h = unify h (quoteTerm zero)
inspect _ _ = typeError []

macro
  probe : Term → Term → TC ⊤
  probe t h = bindTC (inferType t) λ u → bindTC (normalise u) λ v → inspect v h
```
