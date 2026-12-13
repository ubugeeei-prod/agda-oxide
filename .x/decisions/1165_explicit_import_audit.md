# Enforce explicit imports in maintained code

Enforce [the import convention](1162_explicit_imports.md) through the
[incremental lint rules](0352_incremental_io_boundary_lint.md). Group
inputs by directory so changing a source reruns its local check. Cover
OxCaml implementations, interfaces, tests and developer tools, including
the fixture harnesses. Use the self-check inventory for colocated Agda
proofs. Leave external projects, fixture inputs and strings containing
Agda examples outside the policy. The language accepted by the checker
is unchanged.

The pinned compiler represents both `let open M in e` and `M.(e)` as
`Pexp_open`. In a parser probe only the qualified form started its open
declaration at the module expression. Check those two locations because
parentheses can move the enclosing expression's start. Visit nested
expressions and signatures too. This permits `M.(a, b)` and qualified
expressions. Reviewers still judge the size of each selection.

For Agda, read significant tokens at each nesting depth and reuse the
directive parser. Every `open` needs its own `using` list. An empty list
can accompany renaming, and a nested module argument cannot supply the
outer list. A qualified `import` needs no selection.

## Evidence

At `dea0778a` the generated inventory matched 364 authored OxCaml files
and 139 proofs. The proof import audit passed. Before the OxCaml migration
`dune build -j 2 @lint` reported broad opens in 20 directories. There is
no allowlist for existing violations.

`dune build -j 2 @.x/verify/runtest` passed. Two temporary mutations
compiled separately. Skipping the absent-list rejection after parsing
Agda directives failed the Agda test. Skipping the open-declaration
location check failed the OxCaml test. All 24 verifier cases passed again
after restoring both checks.

The migration used the compiler's resolved identifiers to qualify
constructors and value references in 102 files. Where a record type
is known, later fields can use the inferred type. Source case helpers
are selected explicitly. The combined lint target passed after the
migration. The I/O audit recognizes only the three named unary bridge
primitives in lib/cranelift/cranelift.ml alongside the existing compiler
entry. The bridge owns code buffers and does not gain file or channel
operations.

The four nonempty playground examples also name the bindings they use.
The initial vector example keeps its intentional length error. Both
Agda 2.8.0 and Ag2O rejected it at line 15 and accepted the corrected
vector, arithmetic, word and evaluator examples. The browser suite
exercises these embedded strings separately from the source audit.
