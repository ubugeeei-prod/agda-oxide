# Shared variable nodes and solution binders

Compare `3ec5fe5` with the same checkout after three allocation sites
reuse immutable term nodes. [`Term.var`](../../../../agda-oxide/semantics/core/term/term.ml)
returns one preallocated `Var` node for each index below 64. Quotation of
a rigid variable and the variable arguments of a fresh metavariable term
use it. Every lambda that wraps a metavariable solution shares one binder
record instead of allocating `explicit "x"` each time. Terms are
immutable and no code compares these nodes physically, so sharing only
changes memory.

An allocation profile of `Data/Nat/Properties.agda` at `4cb7856` that
tracked promotions to the major heap attributed 8.2% of promoted words to
`Term.explicit` and the lambdas in `Unify.install`. Another 4.2% came
from metavariable terms in `Context.meta_term`, and several percent from
the variable heads built by `Eval.quote`. These are the terms that
definitions, types, and solutions retain.

Both builds use the pinned OxCaml `5.4.0-ox9` development build of
`agda-oxide/bin/agx.exe` on an Apple M5 Pro with macOS 26.4.1. Each
observation runs `agx check --jobs 1 --diagnostics compact --color
never` with the standard library include, and the agda-categories
include for that workload, in a fresh process. Pairs alternate build
order, and every pair produced identical stdout, diagnostics, and exit
status. macOS `/usr/bin/time -lp` supplies user CPU time, retired
instructions, and maximum RSS. The host load average varied between 40
and 110 during collection, so user CPU is noisy and wall time is only
kept in the samples.

| Workload | Pairs | Instructions M, before / after | User CPU s, before / after | RSS MiB, before / after |
| --- | ---: | ---: | ---: | ---: |
| `Data/Nat/Properties.agda` | 8 | 3,600.8 / 3,325.6 | 0.375 / 0.360 | 94.6 / 81.8 |
| `Data/Nat/Properties`, `Function/Bundles`, `Algebra/Bundles` | 4 | 4,928.3 / 4,517.0 | 0.680 / 0.630 | 111.0 / 88.6 |
| agda-categories `Categories/2-Category.agda` | 5 | 30,516.5 / 28,984.7 | 3.14 / 3.05 | 365.6 / 294.0 |

The table reports medians. Retired instructions fell by 7.6%, 8.3%, and
5.0%, and peak RSS by 13.5%, 20.2%, and 19.6%; no instruction or RSS
ranges overlap. Less retained data means less marking and promotion work
in the collector. The user CPU ranges overlap except for the
three-module batch, which fell by 7.4%.

Both builds also checked each of the 1,187 standard-library modules as a
root in a fresh process with identical output and exit status: 752
accepted and 435 rejected.

[Samples](samples.csv)
