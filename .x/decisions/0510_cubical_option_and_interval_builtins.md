# Cubical modules are checked as far as the interval

[The kernel step](0496_cubical_interval_kernel.md) gave agx the interval
and the strict universes, but agx still refused `--cubical` outright. This
step accepts the option. agx now binds the interval part of
`Agda.Primitive.Cubical` and refuses at the first builtin it cannot back.

## Rule

- **Options.** `--cubical` and `--erased-cubical` are no longer refused.
  [`Options.cubical`](../../agda-oxide/semantics/elab/options/options.mli) reports
  the variant. The options lane already followed upstream `cubicalFlag`:
  either variant implies `--cubical-compatible`, `--without-K`, and
  `--two-level`, and the import rule treats the two variants as jointly
  infective. agx honours `--two-level` only under a cubical mode. Its only
  effect there is the strict universes, and agx refuses those where they are
  named (below). An explicit `--two-level` without a cubical mode stays
  refused.
- **Primitive modules.** `Agda.Primitive.Cubical` and
  `Agda.Builtin.Cubical.Path` are embedded verbatim from upstream. Upstream
  skips option checks on import for its always-available primitive modules
  (`getOptionsCompatibilityWarnings` with `isPrim`, and `primitiveModules` in
  `Agda/Interaction/Library.hs`), so agx skips them for
  `Agda.Primitive.Cubical`. `Agda.Builtin.Cubical.Path` is still checked:
  importing it without a cubical mode is upstream's `InfectiveImport`.
- **Builtins.** Under a cubical mode, agx binds the following:
  - `CUBEINTERVALUNIV` binds a sort name for `IUniv`, whose sort is `SSet₁`.
  - `INTERVAL` binds `I : IUniv`. `IZERO` and `IONE` bind `i0` and `i1`.
  - `primIMin`, `primIMax`, and `primINeg` are checked against `I → I → I`
    and `I → I`. Negation records the endpoints and connections that it
    builds.

  Without a cubical mode, these builtins are rejected, as upstream's
  `requireCubical` rejects them. Every other cubical builtin (`ISONE`,
  `PARTIAL`, `PATHP`, …) and the Kan primitives are still refused as
  unsupported. So any module that imports `Agda.Primitive.Cubical` stops
  at `BUILTIN ISONE`.
- **Strict universes.** `SSet` and `SSetω` are now names of `Agda.Primitive`,
  as upstream has them. Under `--two-level`, `SSet` is also in scope
  implicitly, as upstream's implicit `open import Agda.Primitive` makes it.
  Without `--two-level`, using either name is rejected with upstream's
  `Universe SSet is disabled (use option --two-level to enable SSet)`. With
  `--two-level`, it is refused as unsupported.

## Soundness

Under `--cubical`, a module that never reaches the cubical builtins is
checked exactly as a `--without-K --cubical-compatible` module. Cubical Agda
changes the language only through the following:
- the builtins (path lambdas need `PathP`, and partial elements need
  `IsOne` and `Partial`);
- the Kan operations;
- the strict universes, which `--two-level` adds;
- higher inductive types, whose path constructors need `PathP`.

agx refuses each of these where it appears. Upstream's warnings for indexed
matches (`UnsupportedIndexedMatch`) are not errors, so accepting such a match
agrees with upstream.

The interval builtins agx binds reduce and convert as decision 0496
specifies. The proof lane's records 0498 and 0501 prove that the
normal-form comparison decides equality in the free De Morgan algebra, and
that the reductions preserve the value. Both are specification proofs about
the algorithm, not refinement of the OCaml.

## Evidence

- A correction made after the first push: pinned Agda loads
  `Agda.Primitive.Cubical` before every cubical module. A module of its own
  that binds `INTERVAL` therefore fails with `[DuplicateBuiltinBinding]`
  (checked with Agda 2.8.0). The first push accepted such a module. agx now
  rejects these builtins outside `Agda.Primitive.Cubical`, and an
  `elab_test` case covers that. The interval's conversion is covered by the
  `unify_test` cases and by the proof lane's exhaustive comparison with the
  De Morgan model.
- The feature snapshots change only in their diagnostics. ch45, ch46, ch44
  and ch47 cases that agx refused for `--cubical` are now refused at
  `BUILTIN ISONE` or at the strict universes.
- ch47 `ex12` is now rejected with upstream's message instead of
  `not in scope: SSet`.
- ch45 `ex08` was rejected with "module not found". It is now refused at
  `ISONE`, because agx checks `Agda.Builtin.Cubical.Path` before the
  infective check. Upstream checks the import first and then reports
  `InfectiveImport`.

- The testbox corpus at `82552159` gives the same outcome for every file
  before and with this change: standard_library 831 / 1,187,
  agda_categories 284 / 502, and cubical 1 / 1,091. The Cubical fixture is
  still checked without its library flags.

## Next

- `IsOne`, `Partial`, `PartialP`, `itIsOne`, `IsOne1`/`IsOne2`,
  `isOneEmpty`, and `primPOr` in the strict universes. `primTransp`,
  `primHComp`, and `primComp` declared, but refused at use until their side
  conditions and computation rules are implemented.
- `PathP`, path lambdas with boundary checks, path application with its
  endpoints, and path eta.
- Apply the corpus fixture's flags (`--cubical`), so that the Cubical
  library is no longer checked without them.
