# Styles

`ag2o-styles` models [StyleX](https://stylexjs.com/): typed style
declarations, merging in which the last declaration wins, one atomic class
per property and condition, and a stylesheet extracted ahead of time.
[Decision 1332](../../../.x/decisions/1332_typed_declarative_ui.md)
describes how it fits the UI libraries.

| Module | Contents |
| --- | --- |
| `styles.css` | Conditions, properties, their value types, CSS text and class codes |
| `styles.atomic` | Declarations, merging, atomic classes, extraction and their theorems |
| `styles.examples` | Merged styles and an extracted stylesheet, evaluated by both checkers |

```agda
base : Style
base =
  padding ≔ px 8 ∷
  color ≔ rgb 0 0 0 ∷
  hover ∶ color ≔ rgb 0 0 255 ∷
  wide ∶ margin ≔ auto ∷ []
```

Each property has its own value type: `padding ≔ auto` and `color ≔ px 4`
are type errors, and `margin` accepts `auto` where `padding` does not.

## Theorems

| Name | Statement |
| --- | --- |
| `last-wins` | Merging `a` and `b` takes `b`'s value of a property where `b` declares one and `a`'s otherwise |
| `deterministic` | The class list depends only on the resolved values |
| `one-class-per-key` | No two classes of an element set the same property under the same condition |
| `extract-covers` | Every class that `props` gives styles from a table has a rule in the stylesheet extracted from that table |

Extraction emits one rule per declaration; equal declarations give equal
rules, so a build may drop the repeats without changing the result.

## Checker gaps

Ag2O checks a clause's right-hand side in the context of the case tree
rather than the clause. After an earlier clause matched `refl : c ≡ c′`, a
pattern lambda that matches `refl` on a pair equation in a later clause
meets the reflexive equation `c = c` and is rejected without K. Agda
accepts it. `_≟ᵏ_` therefore uses `cong fst` and `cong snd`. The minimal
reproduction is in the decision record.
