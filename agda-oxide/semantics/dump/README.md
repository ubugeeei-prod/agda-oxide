# Checked HIR dump

`ag2o dump hir` exposes a human-readable dump for debugging and snapshot review.
Programmatic consumers use the typed, in-memory checked representation. The
dump version identifies the renderer and the text can evolve.

`Hir_dump.render` takes a successful `Check.t` and emits the versioned
inspection DSL headed `agx-ir hir v2`. Rendering reads the arena and preserves
the checker's evaluation budget.

```text
agx-ir hir v2
module Demo [bytes=422, own=9, checked=11]

fn @Demo.choose : {A : Set[@lzero]} → (_ : @Demo.Choice) → (_ : %1) → (_ : %2) → %3 {
  bind
  bind
  split $1 : @Demo.Choice {
    | #Demo.left [ordinal=0, fields=0] → {
      bind
      bind
      return %1
    }
    | #Demo.right [ordinal=1, fields=0] → {
      bind
      bind
      return %0
    }
  }
}

?0 [token=157, frozen=false, kept=false] = λ (x) → ⟨λ (x) → %1 | []⟩
```

## Declarations

Every declaration starts with `fn`, `data`, `record`, `ctor`, `axiom`, or
`primitive`, followed by its qualified symbol and type. Definitions appear
in elaboration order, including dependencies when first loaded, private and
generated definitions, constructors, and record projections. Intrinsic prelude
entries appear by reference. In the header, `own` counts source-owned
declarations and `checked` counts printed entries in the arena. Per-definition
source spans and access modifiers are unavailable in the arena.

Square brackets carry definition-specific flags and lists. Omitted datatype
lists are empty. A function's optional `constant =` statement shows its
stored value. `bind` consumes an argument and `bind = term` adds a local
binding. A split uses `$n` for the oldest-first case-tree slot. Each `|` arm
shows its constructor when available and carries its exact ordinal.
`missing` identifies an absent arm. `unreachable` identifies an existing
tree node. A match on string or character literals prints
`split_literal $n`, one `| literal → { … }` arm per literal,
and a final `| _ → { … }` fallback.

## Terms and values

```ebnf
term        = binder "→" term | "λ" binder "→" term | application
application = projection { projection }
projection  = atom { ".[" global "," integer "]" }
atom        = reference | literal | sort | "(" term ")"
```

- `@name` names a definition, `#name` names a constructor, and `?n` names a
  metavariable. A suffix such as `#2` distinguishes repeated qualified names
  by declaration order. A name that contains DSL punctuation or whitespace
  is quoted after the sigil. Controls and malformed bytes are escaped.
- `%n` is a de Bruijn index with `%0` denoting the newest binder. Binder
  delimiters are `(x : T)`, `{x : T}`, and `{{x : T}}` for explicit,
  implicit, and instance binders. A leading `.` marks irrelevance.
- Application associates to the left, so `f g x` means `(f g) x`. The
  right argument of `f (g x)` needs parentheses. Postfix projection
  `.[@field, index]` binds tighter than application. An application used as
  a projection receiver is grouped as `(f x) .[@field, 0]`.
- The arrow associates to the right, and lambda bodies extend to the end of
  their enclosing expression. Arrows and lambdas used as operands are grouped.
  Sort levels stay visible in `Set[level]`, `Prop[level]`, and `Setω[n]`.
- The metavariable section follows encounter order. Values use `^n` for
  rigid levels and brackets for stored elimination spines. Constructor values
  carry comma-separated arguments in parentheses. A closure
  `⟨body | [environment]⟩` keeps its body and captured environment separate.

A limit failure reports a reason without a partial dump. The colocated Agda
model covers ordered, bounded emission and precedence decisions. Native
tests check the printed DSL against actual checked terms and case trees.
