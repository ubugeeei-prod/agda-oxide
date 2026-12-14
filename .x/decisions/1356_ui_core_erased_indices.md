# Erase the type-only indices of `ui.core`

Lane C compiles `ui.core` views to a runtime. Every implicit argument of a
constructor became a field there, so `element` carried ten fields. Five
were indices that only type the view (`p q ε φ k`), and one was the instance
proof `produces t ⊑ k`. This record erases what Agda's erasure rules
allow.

## Rule

`ui.core` turns on `--erasure`. Pinned Agda 2.8.0 treats the flag as
infective, so every module that imports `ui.core` turns it on too: `ui.ssr`,
`ui.core_examples`, the website's `agda_demo` modules, and the
`.x/fixtures/html_syntax` cases. A user's component module needs
`{-# OPTIONS --erasure #-}` as well.

These are erased (`@0`):

- the fault index (`Faults`) of `Signal`, `Prop`, `Props`, `View` and
  `Children`, and every fault variable of their constructors;
- the kind index (`Kind`) of `View` and `Children`, and every kind variable;
- the instance proofs `phrasing ⊑ k`, `produces t ⊑ k` and `Void t` of `text`,
  `show`, `element` and `void`;
- the fault index of `sample-now`.

`ui.ssr` takes the same arguments erased in `current`, `props`, `render`,
`render-setup`, `children`, `items`, `choose`, `serve`, `first-render`,
`island-agrees`, `mount`, `adopt`, `hydrate` and `hydration-correct`.

## What cannot be erased yet

- **Availability.** `ui.ssr` computes the type of a rendered value from it:
  `Avail ready A = A` and `Avail mayWait A = Status A`. `current`, `render`
  and `both` match on it. With an erased availability, both checkers refuse
  the split: Agda reports `[SplitError.UnificationStuck]`, and Ag2O reports
  "cannot use p₁ ⊔ q as a run-time solution for p". Erasing it needs a first
  render that always returns `Status`, with an erased proof that a ready view
  never waits. That is a change to `ui.ssr`, left for a later step.
- **Value types.** `observe`, `constant`, `map`, `combine`, `async`, `attr`,
  `each` and `on` mention their type arguments in field types (`A`, `A → B`,
  `Attr t A`, `Event t P`). Agda 2.8.0 rejects an erased variable there with
  `[UnusableAtModality]`. A backend that drops types already drops these.

## Constructor layouts

The run-time fields after erasure, in order, with hidden fields in braces
and the data parameter `R` omitted:

| Constructor | Fields |
| --- | --- |
| `observe` | `{A} r` |
| `constant` | `{A} x` |
| `map` | `{p} {A B} f s` |
| `combine` | `{p q} {A B C} f s s′` |
| `async` | `{p} {A B} s task` |
| `on` | `{P} event handler` |
| `attr` | `{p} {t A} key signal` |
| `Props.[]` | `{t}` |
| `Props._∷_` | `{p q} {t} prop props` |
| `text` | `string` |
| `show` | `{p} signal` |
| `element` | `{p q} t props handlers children` |
| `void` | `{p} t props handlers` |
| `switch` | `{p q r} condition then else` |
| `each` | `{p q} {A} signal item` |
| `suspense` | `fallback content` |
| `catch` | `{p} fallback content` |
| `island` | `{p} component` |
| `nested` | `{p} component` |
| `for` | `{p q} {A K} eq key signal item` |
| `Children.[]` | none |
| `Children._∷_` | `{p q} view children` |

`element` goes from ten fields to six, `text` from three to one, and
`void` from eight to four.

## Evidence

Pinned Agda 2.8.0 checks every module of `lib/agda/ui`. Ag2O checks the same
modules, the website demos, and the `html_syntax` cases, whose desugaring is
unchanged.

The keyed list `for` came after this record. It keeps its decision of
equality `eq` and its key function at run time, because reconciliation needs
both.


The error rows of [decision 1369](1369_typed_error_rows.md) came later. They
add only erased arguments, so the table above still holds.
