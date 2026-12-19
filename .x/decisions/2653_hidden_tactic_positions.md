# Distinguish a hidden binder tactic from an unknown attribute

The parser records the leading token of a tactic separately from
its body. A hidden argument in a function type can use that tactic.
Mark only that token on a relevant, typed, unpatterned hidden binder
without a separate quantity. Keep the guard inside tactic expressions
and on non-hidden arguments. The latter remain conservative where
Agda reports UselessTactic.

Agda 2.8.0 and the new checker accept the reduced hidden tactic
with `-Werror -WnoUnsupportedIndexedMatch`. The old checker blocked
on MisplacedAttributes. All four modes now check the 75 definitions
of Cubical Mini's `Meta.Extensionality`. A withheld reflection still
blocks `Meta.Copattern` at line 201. Substitution used 32 KiB more
at peak under concurrent load.

See the [control measurements](../bench/history/2026_12_19_hidden_tactic_positions/README.md).
