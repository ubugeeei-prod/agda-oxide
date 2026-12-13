# Licensing and provenance

## Project code

The owner selected MIT for original agx code; the root `LICENSE` contains the
grant. This grant does not relicense external fixtures or dependencies. No
OxCaml implementation is copied from upstream Agda or from the fixtures.
The embedded Agda builtin sources include the pinned `HCompU`, `Equiv`,
and `Glue` modules.
The library retains and installs [Agda's license](../../agda-oxide/semantics/library/agda_license.txt).

## Compatibility fixtures

Keep external repositories in `.x/fixtures/git/` as revision-pinned gitlinks.
Preserve original filenames, license texts, copyright notices, and per-file
exceptions. The manifest records the inspected revision and notice digests.
Reassess notices when a revision changes. A repository's headline license is
insufficient evidence for every file it contains.

The standard library's `LICENCE` contains its permission grant and contributor
copyrights. Cubical's `LICENSE` explicitly identifies per-file exceptions; its
reflection tactic carries a BSD-3-Clause notice. Neither fixture is linked into
the agx executable, relicensed, or copied into the production source tree.

The expanded [manifest](../fixtures/manifest.json) records upstream license
labels separately from file hashes. For entries marked `NOASSERTION`, a README
digest identifies provenance only. No license grant is inferred. Schmitty
uses the Anti-Capitalist Software License 1.4. The Books checkout distinguishes
code and prose. These repositories remain external gitlinks. Keep them out
of release archives and review their terms before redistributing any contents.

System Fω carries a BSD-3-Clause repository license. Its `Substitution.agda`
credits an adaptation of `Data.Fin.Substitution` from the Agda standard
library. Preserve that attribution alongside the repository license and
review both upstream notices before any redistribution. The manifest pins
the digest of the credited source as well as the license.

Kitcat is an external AGPL-3.0 fixture. Graded Type Theory, Equality and
Cubical Categorical Logic carry MIT notices. Preserve the pinned notices
and keep these four gitlinks outside release archives.

## Developer tools and the future native executable

OxCaml's pinned `LICENSE` distinguishes the OCaml Core System's LGPL-2.1 terms
and linking exception from Jane Street-only files under MIT. Inspect the actual
runtime components included in a standalone executable and preserve their notices.
Using the compiler during development is different from redistributing it.

The native adapter pins five direct Cranelift crates to 0.134.0. The
[lockfile](../../lib/cranelift/Cargo.lock) records the complete
resolved graph and registry checksums; [retained notices](../../lib/cranelift/notices.md)
cover all 47 locked third-party crates, including build-only and target-specific
dependencies. Cranelift/Wasmtime use Apache-2.0 WITH LLVM-exception. The remaining
graph selects MIT where offered, Zlib for foldhash, and also retains Unicode-3.0
for unicode-ident. Some published Wasmtime crates omit a license file; their
declared common license is retained from the pinned cranelift-codegen archive.
An artifact-specific inventory remains required before shipping a native release.

Native verification compares the complete locked Cargo metadata with these
notices and the grants in the downloaded source archives. The owned
[Cargo check](cargo.ml) rejects unreviewed direct dependencies, registries,
license expressions, missing inventory rows, and missing license text. Unicode
grants and source NOTICE files are checked separately. The explicit shared-license
exceptions name reviewed package versions; they do not apply to arbitrary crates.

Upstream Agda is an independent test oracle. Do not copy its implementation into
agx. Its role as an external development tool must stay separate from distributed
runtime components.

Before publishing a native release, retain the exact dependency lockfiles,
source revisions, license texts, required notices, and an artifact-specific
inventory. No native release or package license audit has been completed yet.
