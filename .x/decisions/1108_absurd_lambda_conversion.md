# Compare checked absurd lambdas

Cubical.Categories.DistLatticeSheaf.Base passes several separately
written `λ ()` expressions as empty finite vectors to the same cone
construction. Distinguishing the generated helpers blocked elaboration
at 149:66. Sharing a single named empty function across those four uses
in a standalone control moved the first diagnostic to the obligation
corresponding to line 245.

Agda 2.8.0 uses [bothAbsurd](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Conversion.hs#L2254-L2265)
for two generated absurd lambdas and verifies their clauses have no
bodies. Store one boolean per global, set only after the elaborator
has checked the bodyless clause synthesized for an absurd lambda.
The marker avoids relying on user-controlled spellings. Require two
rigidly blocked applications with active, unsealed helpers. Ordinary
function comparison still checks their domains before applying them.
The change leaves emptiness checking, ordinary clauses and braced
pattern lambdas alone.

With `--safe --double-check`, pinned Agda agrees with all four local
evaluators on separate empty lambdas, their applications to different
variables, and applications of a single empty lambda. Named bodyless
clauses, mixed named and anonymous definitions, separate braced lambdas
and an inhabited domain all fail. Native checks cover 26 patterns,
3,000 differential cases, 29 term tests and 203 unification tests.
A direct unifier test distinguishes the helpers from definitions with
similar names and checks that sealing a helper disables the rule.

## Cost and remaining work

For `check --jobs 1 --diagnostics compact` on the official97
DistLatticeSheaf modules, compare 12355414 plus the copied-projection
fix before and after adding the absurd lambda marker. The marker
adds one word to each global record. Both binaries checked 207
definitions in Diagram. The single pair below was run alongside other
builds. Wall and user time rose while RSS and retired instructions
fell. No speedup is claimed.

| Diagram | Real s | User s | Maximum RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 30.68 | 29.49 | 2404958208 | 289407294424 |
| After | 31.31 | 30.23 | 2168422400 | 288855330962 |

Base now reaches 245:15, where the hidden arguments of
`isPropIsConeMor` still leave a metavariable. This is a changed
diagnostic and does not count as a checked module.
