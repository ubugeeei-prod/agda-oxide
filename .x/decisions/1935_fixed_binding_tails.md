# Recognize binding heads required by fixed tails

A name such as `Σ` can stand alone or start a binding notation. A plain
`꞉` that cannot be an atom or a binder can require the notation before it.
For example, the visible alternative `_꞉_↦_` needs a `↦` in the same
sequence. When the only remaining candidates consume `꞉` immediately
after their first binder, the head two tokens before it is required.
Availability is an overestimate based on the literal parts. The usual
parser checks their order and precedence and elaboration checks the
binder.

Use this inference in the fallback for more than four optional tokens.
Continue to enumerate only readings with at most four remaining choices.
A mixed case with three required `Σ` heads keeps three ordinary `Π`
names available as operands. The source tests also exercise a malformed
binder, a genuinely ambiguous expression and choices above the limit.
Pinned Agda 2.8.0 checked the reduced positive and rejected the reduced
negative forms. The native mixfix and full elaboration suites passed.

The original TypeTopology roots `UF/CoconesofSpans.lagda` and
`SyntheticHomotopyTheory/Circle/Integers-SymmetricInduction.lagda`
formerly exceeded the alternate-reading limit. They now check 177 and
57 definitions with identical output across all four Ag2O evaluators at
the [default limits](1930_type_topology_substitution.md). Pinned Agda
2.8.0 checked each fresh root with manifest flags and
`--no-libraries --double-check`, reusing checked imports in the clean
export of pin `db9692d2733ffa5dca6256b6ad35e61cc53ccce3`.

Same-output reference-mode ABBA controls on pinned OxCaml 5.4.0+ox had
user time ranges of 0.591–0.791 s before and 0.586–0.605 s after for
original `UnivalentClosureProperties.lagda`, 0.088–0.107 s before and
0.088–0.092 s after for the Agda Prelude file `Tactic/Nat/Auto/Lemmas.agda`,
and 0.094–0.101 s before and 0.086–0.089 s after for
`Tactic/Nat/NF.agda`. Peak RSS differed by less than 0.4 MB across control
samples. The measurements used a shared host and two samples per build.

The baseline is `28434c186`, binary SHA-256
`e07e86091ebc4f938631c77419e29d795d9b8ac6cca13a6d3198c331bacaef85`.
The candidate binary SHA-256 is
`f8966e5baeb3ebeaec03270ac4a8b6627c77794df93c10e67f8141eb55198cc8`.
See the [verified additions](../bench/history/2026_12_15_type_topology_fixed_binding_tails/additions.txt),
[replay records](../bench/history/2026_12_15_type_topology_fixed_binding_tails/replay.tsv),
and [raw samples](../bench/history/2026_12_15_type_topology_fixed_binding_tails/samples.tsv).
