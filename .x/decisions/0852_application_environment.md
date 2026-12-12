# Traverse variable arguments in environment order

After [sharing closed arguments](0836_closed_record_arguments.md),
`Data.Rational.Solver` checks at the default budget. A macOS sample
of that check at `dd2d1c5d` put 635 of 3,094 main thread samples in
`Term.lookup`. When an application passes the enclosing context to
a function, reading its spine from right to left visits the variables
in increasing de Bruijn index order. Starting each lookup at the head
of the linked environment walks a quadratic number of cells.

Keep the original environment for evaluating other subterms and a
tail paired with the index of its first cell. After reading slot
`i`, the next cell represents slot `i + 1`. A later slot skips the
gap from that cell. A smaller or repeated slot restarts from the
original environment. No environment is copied or retained beyond
the application. A run from zero through `n` now takes linear work.
An adversarial permutation can still require quadratic traversal.
The evaluator preserves operand order, capture, lookup errors and
the existing depth and step charges.

The native test compares an 80-variable application and a mixed
spine with independent argument evaluation. It also checks invalid
indices. Agda 2.8.0 with `--double-check` and both agx builds accept
a six-variable permutation with duplication and a nested successor,
and reject an incorrect index. The [paired results](../bench/history/2026_12_12_application_environment/README.md)
include those budget boundaries and previously accepted modules.
Whether a different environment representation pays for arbitrary
access patterns remains open.
