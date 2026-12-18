# Retry a shadowed opening at a stranded delimiter

A clause in MLTT.Statics.Presup binds `⊢s` as a local proof.
A nested signature also uses the first part of `_⊢s_≈_∶_`.
Reading the local variable first leaves the later `≈` stranded.

On a failed expression parse, include the opening of a visible
multipart notation in the set of alternative readings. Reuse the
existing bounded subset search and ambiguity check. Leave successful
name-first readings, constructor patterns and single-part operators
unchanged.

Agda 2.8.0 with double checking and the new checker both accept the
small shadowing example. Tests cover a standalone reference and a
missing delimiter. Both the MLTT and NonCumulative.Ascribed Presup
modules pass ordinary Agda 2.8.0 and the release checker.

See the [control measurements](../bench/history/2026_12_18_shadowed_mixfix_opening/README.md).
