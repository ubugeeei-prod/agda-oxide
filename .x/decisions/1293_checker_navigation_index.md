# Checker navigation index

## Decision

Hover and go to definition read a navigation index that the checker builds
while it checks a document, instead of matching the word under the cursor
against the document's parser outline.

- Elaboration records each resolution of a written name through the state of
  the module being checked: the byte span of the token and what it resolved
  to (a global definition, overloaded constructors, a local variable with its
  context, a generalizable variable, a module, a sort, or a literal and the
  builtin that types it). Recording happens only when the caller passes
  `~navigate` to `Check.run` or `Check.from_syntax`.
- Only the root module's occurrences are kept. Declaration sites and `BUILTIN`
  bindings are kept for every module the check loads, including the embedded
  builtin modules.
- After the outcome is decided, `Elab.navigation` prints every symbol into a
  plain `Navigation.t` that shares nothing with the session, so a failed check
  still yields the occurrences resolved before the failure.

The recording points are few and named by responsibility:
`Heads.head_of_entity` and `head_of_name` for names in expressions, the
resolution of overloaded constructors, `Patterns.constructor_pattern`,
postfix projections, mixfix parts after the first, literals, opened and
imported module names and the names an import directive lists, clause heads,
`BUILTIN` pragma names, and declaration sites through `Session.fresh` and
`Session.declare` (fields through `Session.note_declaration`).

## Rationale

The checker already knows scope, shadowing, imports, renaming, overloaded
constructors, and builtin bindings. A textual lookup cannot resolve imported
names, qualified names, operator parts, locals, or builtins, and it shows a
source line instead of a type.

Printing at the end, rather than at each occurrence, keeps the cost on the
checking path to a table insertion. The printer gets its own allowance of one
million steps; the checker's fuel and depth are restored afterwards, so the
check's results, including its remaining steps, are those of a check without
the index.

## Bounds

- At most 65,536 occurrences per check; later occurrences at new positions
  are dropped and the index is marked truncated.
- At most 262,144 declaration sites and module sites.
- Each printed type is cut at 2 KiB, and all printed text at 4 MiB.
- Doc comments read at most 4 KiB before a declaration.
- Mixfix part search scans at most 4,096 tokens after the first part.
- The binder of a local variable is the nearest earlier name token of the
  same spelling that no resolution claims, searched over at most 65,536
  tokens. This is an approximation: binders are not recorded.

## Builtin documents

Embedded builtin modules have no file. Their sites carry the `<builtin>/`
path and the embedded source. Editors open them as read-only documents named
`agx-builtin:/Agda.Builtin.Nat.agda`: the scheme `agx-builtin`, and the module
name with the `.agda` suffix as the path. `Agda.Primitive` is provided by the
kernel and has no source, so its names (`Set`, `Level`, `lsuc`) have no site.

## Evidence

- `agda-oxide/semantics/elab/resolutions_test.ml` checks builtins (`Nat`,
  `suc`, `_+_` used as `+`, literals, `refl`, `_≡_`, `Set`, the interval `I`
  and `primINeg`), imported files with their doc comments, `using` and
  `renaming`, `import … as`, qualified names, record fields and projections,
  constructors, mixfix parts, shadowed locals, multibyte names, a failing
  check whose diagnostic is unchanged, and an unparsed source.
- `agda-oxide/semantics/navigation/navigation.agda` proves the lookup
  specification; `navigation_test.ml` compares the native lookup with it.

## Open questions

- Record field names in `record { f = … }` expressions and copattern heads
  are not recorded.
- Binder sites of locals are found by spelling, not recorded by the binder.
- A check that reuses an import snapshot (`from_syntax_cached`) does not
  record sites of the reused imports.
