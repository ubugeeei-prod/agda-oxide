# Recount self-hosted specifications and accept default modalities on arrows

The owner's goal is that ag2o checks every authored `.agda` file under
`agda-oxide/` and `lib/`. This record recounts the inventory of
[`1294`](1294_self_hosting_inventory.md) and closes one checker gap that
constrained how specifications are written.

## Every authored file is checked in all four modes

The `@@self` rules come from `Check_rules.self` and
`Check_rules.libraries`. Each rule lists the colocated specification
explicitly and adds a `glob_files` over its directory, so sibling proofs
such as `natural_division.agda` are checked without their own entry.

On `main` at `8a4c036e`:

| Root | Authored `.agda` | In `@@self` |
| --- | ---: | ---: |
| `agda-oxide/` | 276 | 276 |
| `lib/` | 143 | 143 |
| `.x/` outside `.x/fixtures/` | 55 | 55 |

`dune build @@self` with an ag2o built from that commit exited 0 after
2 min 58 s of wall time. It ran the reference, cached, native and
projection modes over every file. Every rule except one passes `--safe`.
The exception is the rule for the libraries whose `.agda-lib` declares
them foreign (`lib/agda/ffi_js`, `lib/agda/ffi_ui`). Those libraries
postulate JavaScript bindings. CI runs the alias through
`./x check --full --no-cache`.

A pass means acceptance only. The same build refuses each of these
violations: K under `--without-K`, a postulate under `--safe`, a
non-decreasing call, a missing clause, and an unsolved goal. It still does
not show that the OCaml implementations refine their models.

## Default modalities on arrows

Agda 2.8.0 accepts `@ω`, `@plenty` and `@relevant` on an arrow domain and
`@relevant` on a binder, without `--erasure`. ag2o accepted `@ω` and
`@plenty` on binders only ([`2218`](2218_unrestricted_binder_quantities.md)),
and refused the rest with `expected @0 or @erased`.

The arrow grammar now reads an unrestricted quantity. Binders and arrows
read `@relevant` as a relevance annotation that keeps the domain relevant.
A second relevance annotation on the same domain is a conflict, a dot
included, as Agda's `Conflicting attributes: @irr @relevant` requires.
Arrow elaboration erased every annotated domain. It now erases only a zero
quantity, so `@ω A → B` is the plain arrow. The refusal message for an
unknown arrow attribute is unchanged, so no feature snapshot moves.

`grammar_tokens.agda` models the relevance reading and the arrow quantity.
`expression_binders.agda` computes with a function of type
`@ω ℕ → @plenty @relevant ℕ → ℕ` and passes it where `ℕ → ℕ → ℕ` is
expected. Pinned Agda (`--double-check`) and all four ag2o modes accept
both files.

## Gaps from 1294 that are closed

* `@irr` and `@irrelevant` parse on arrows and binders.
* Natural-number constants are no longer limited to 2^128.
* Type mismatches name bound variables as written. For example,
  `comm m n = refl` against `m + n ≡ n + m` reports
  `(m + n) ≡ (m + n) !=< (m + n) ≡ (n + m)`.
* Both checkers put the shared `lib/proof_prelude` on the include path
  (`Proof_stamp.prelude`).

## Remaining gaps

The specifications do not need these features. Agda 2.8.0 accepts each of
them under `--safe`, and ag2o refuses:

* `@shirr` and `@shape-irrelevant`. Treating shape irrelevance as
  relevance would accept uses Agda rejects. Treating it as irrelevance
  would make conversion ignore arguments that Agda compares. It needs its
  own modality.
* `INLINE` on a coinductive constructor.
* `unquoteDecl data`. Update: [`2242`](2242_reflected_datatypes.md)
  closes this gap.
