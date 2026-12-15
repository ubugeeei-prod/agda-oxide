# Recover weakened constructor result parameters

A constructor may bind an untyped field before a later field reveals
its domain. The result parameter can then be a fresh metavariable
applied to variables from part of the telescope. It need not mention
every field, especially after an anonymous argument.

When there are pending equations and generalized dependencies, try the
declared parameter against such a local application. Require a fresh
metavariable, only plain variable arguments and more arguments than
the enclosing context. Keep written variables rigid. Retry constraints
if solutions changed. Retain the kernel sort and complete target checks.

The reduced cases in datatypes_test.ml pass with and without an
anonymous argument. A conflicting projected index and a changed result
parameter fail. Agda 2.8.0 --double-check and all four modes agree.
A prefix-only variant fixed 126:3 in Graded Type Theory
Definition/Typed/Decidable/Internal/Tests.agda but stopped at 344:3.
The final variant reaches a separate matching error at 688:9.
This file remains outside the checked inventory.

## Control

Use the [original-source reference command](../bench/history/2026_12_15_substitution_conversion/README.md#original-sources)
and /usr/bin/time -lp on the pinned compiler for
Definition/Typed/Decidable/Internal/Substitution.agda. Each run
reported the same 1,110 definitions.

| Build | User s | Maximum RSS bytes | Instructions |
| --- | ---: | ---: | ---: |
| f6309d7f | 20.81 | 1711570944 | 175522716634 |
| Local scope | 17.44 | 1711554560 | 175485091408 |
| Local scope | 20.13 | 1712472064 | 175623649753 |
| f6309d7f | 18.45 | 1711915008 | 175492204103 |

Mean instructions rose about 0.03% and peak RSS about 0.03%.
The elapsed workload varied under concurrent use.
