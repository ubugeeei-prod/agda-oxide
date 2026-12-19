# Recognize names inside explicit constructor patterns

Cubical Mini's `Meta.Record` names both an argument and the information
inside that argument in the same clause. Recognize at-signs between
a name and a parenthesized pattern under explicit clause applications.
Leave dots, other attributes and right-hand sides to their own checks.

Agda 2.8.0 and the revised checker accept nested names under suc in
a local clause with `-Werror -WnoUnsupportedIndexedMatch`. Tests keep
the warning guard on dots, terms and unparenthesized patterns.
The pinned file advances from the attribute warning at line 52 to
a separate type error in the generated declaration at line 215.
Peak resident size increased by 1,081,344 bytes on substitution.

See the [control measurements](../bench/history/2026_12_19_nested_clause_patterns/README.md).
