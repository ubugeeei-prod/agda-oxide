# Preserve the unapplied telescope in reflected inference

The macro in `Tactic.Eta` inspects the binders returned by
`inferType` before it constructs an application. A closed definition
already has an elaborated signature that preserves names, visibility
and aliases. Reading it through normalisation can change what the
macro sees.

Keep the checked application returned by ordinary inference. For a
reflected definition, walk the global signature by its actual checked
argument count, including implicit arguments and module parameters.
Instantiate solved metas as in `getType`. Expose a remaining Pi only
when none of its free variables refers to an applied binder and the
existing TC reflector can represent it. Each binder visited costs a
step. The signature is closed before we remove binders, so an
independent suffix needs no index adjustment.

Retain withholding for dependent suffixes and applications that run
past the written telescope. A dependent suffix would require the
unreduced syntax of substituted arguments. A global reduced value
cannot establish that syntax. Goal holes and locals still use their
existing paths.

[Evidence](../bench/history/2026_12_16_inferred_telescopes/README.md)
includes the original module, an executable Agda observation, negative
controls and the cost of constructing the extra reflected syntax.
