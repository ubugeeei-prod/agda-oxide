# Group Playground checks by field

The [example manifest](../../web/playground/examples/dune) includes one
`checks.dune` per menu field. Dune reads these in the parent directory,
so the source paths, executable, runtime budget and negative diagnostic
fixture keep their original meaning. The ungrouped blank example comes
last, as it does in the menu. Each example still has its own action and
its own one-million-step allowance.

The [catalogue test](../../web/playground/src/examples_test.ts) checks the
field includes, each field's members and the entire sequence against the
menu. It reads the same included rules for the worker budget comparison.
An unlisted group or a check in the wrong group now fails the test.

All 115 rule bodies matched the original after sorting. The scoped
`@web/playground/examples/runtest` alias passed with one job, including
the expected diagnostic for vectors. The eleven catalogue tests and the
Playground formatting, lint and type checks passed.
