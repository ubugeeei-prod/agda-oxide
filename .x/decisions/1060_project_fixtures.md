# Pin a broader Agda corpus

The first expansion takes the GitHub Agda language search with at least
70 stars on 2026-12-13 as a reproducible starting rule. Include the four
existing matches and 33 new repositories, plus agda-stdlib-classes,
agda-stdlib-meta, scope, ial, cubical-mini, ps-lenses-agda and
stlc-to-cpsf-agda. The original agda2hs fixture stays in scope. Stars and
language classification change and miss projects that use several languages.
This is an initial inventory. Additional libraries, applications and course
materials can be proposed independently of that cutoff.

Pin gitlinks and reviewed notice digests in the [manifest](../fixtures/manifest.json).
Use shallow fetches for the new repositories. Keep each dependency's sources
in its own checkout. Neither inclusion nor an oracle smoke result claims that
a whole project builds on Agda 2.8.0. Do not run repository setup scripts.

Check every tracked regular source under the declared roots and suffixes.
The 40 new inventories contain 7,647 files. Use the primary library, book
or solution directory where one exists. In particular, check Solutions in
agda-from-nothing and the current directories of Licata's HoTT development.
Its README describes oldlib as an earlier version and that tree contains
a dangling editor lock. The notice audit uses lstat to avoid opening links.
The collector still rejects any selected source that is a symlink.

A single dot selects the repository root. Old manifests and snapshots use
only .agda unless explicitly extended. Include the suffix list in comparisons
to detect denominator changes. Missing dependencies, unsupported Agda dialects,
unfinished exercises and timeouts remain visible. The target is 100% per
inventory, with every discrepancy against upstream investigated separately.
