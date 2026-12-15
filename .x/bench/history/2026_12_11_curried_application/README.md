# Curried application without intermediate closures

Compare `6b262ce` with the same checkout after
[`Eval`](../../../../agda-oxide/semantics/core/eval/eval.ml) applies a value to
several arguments through one loop. When the function is a lambda whose
body is another lambda and another argument follows, the argument goes
straight into the environment. Before, evaluating the inner lambda
allocated a value and a closure that the next application consumed at
once. Each binder taken this way still passes the depth check that
`instantiate` makes, the step budget is charged as before, and the last
argument goes through `instantiate` with its variable fast paths. Both
builds use the pinned OxCaml `5.4.0-ox9` development build of
`agda-oxide/bin/agx.exe` on an Apple M5 Pro with macOS 26.4.1.

An allocation profile of agda-categories' `Categories/2-Category.agda`
at `f5b5071` attributed 53% of sampled minor words to these three
allocations under applications with a lambda head: the environment cell
in `instantiate` and the value and closure of the inner lambda.

Each observation runs `agx check --jobs 1 --diagnostics compact --color
never` with the standard library include, and the agda-categories
include for that workload, in a fresh process. Pairs alternate build
order and every pair produced identical stdout, diagnostics, and exit
status. macOS `/usr/bin/time -lp` supplies user CPU time, retired
instructions, and maximum RSS. The host load average was around 50;
retired instructions are the primary metric.

| Workload | Pairs | Instructions M, before / after | User CPU s, before / after | RSS MiB, before / after |
| --- | ---: | ---: | ---: | ---: |
| agda-categories `Categories/2-Category.agda` | 3 | 37,306.8 / 30,618.4 | 4.33 / 3.86 | 377.4 / 364.8 |
| `Data/Nat/Properties.agda` | 6 | 3,739.2 / 3,621.5 | 0.54 / 0.53 | 94.9 / 94.0 |
| `Data/Nat/Properties`, `Function/Bundles`, `Algebra/Bundles` | 4 | 5,045.5 / 4,920.7 | 0.755 / 0.745 | 110.6 / 110.5 |

The table reports medians. Retired instructions fell by 17.9%, 3.1%, and
2.5%, and no instruction ranges overlap. The agda-categories module used
10.9% less user CPU and 3.3% less peak memory; its user CPU ranges do not
overlap. The standard-library user CPU ranges overlap at the timer's
10 ms resolution.

Both builds also checked each of the 1,187 standard-library modules as a
root in a fresh process with identical output and exit status: 749
accepted and 438 rejected.

[Samples](samples.csv)
