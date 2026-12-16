# Self-hosted specifications

Ag2O checks the Agda specifications and proofs that sit beside its own
implementation. This report covers what that check includes, how closely
it agrees with pinned Agda 2.8.0, and how long each checker takes.
Measurements use Ag2O at `40b9290f1`.

## What is checked

| Root | Files | Ag2O options |
| --- | ---: | --- |
| `agda-oxide/` | 280 | `--safe` |
| `lib/` outside `lib/agda/` | 51 | `--safe` |
| `lib/agda/`, 10 safe libraries | 87 | `--safe` and each `.agda-lib` |
| `lib/agda/ffi_js`, `lib/agda/ffi_ui` | 6 | the `.agda-lib` flags, without `--safe` |
| `.x/` outside `.x/fixtures/` | 53 | `--safe` |

`dune build @@self` checks all 477 files. Every authored `.agda` file under
`agda-oxide/` and `lib/` is included. The only exclusions are two benchmark
inputs under `.x/bench/`, which are not specifications. It runs the reference, cached,
native and projection evaluators one after another. Each file also declares
`--safe --without-K` itself, except the six foreign modules, which
postulate JavaScript bindings. No other checked file postulates anything.
`./x check` checks the same files with pinned Agda
(`--safe --without-K --double-check`). CI runs both checks on `main`
(`./x check --full --no-cache`). A file counts only when both
checkers accept it.

## How strict the check is

Ag2O rejects each of the following, as Agda does: K under `--without-K`, a
postulate under `--safe`, a call that does not decrease, a missing clause
and an open goal.

A differential mutation run broke the specifications on purpose and
compared the verdicts. The operators were:

* bump a literal, swap `true` and `false`, swap `+` and `*`, and replace
  `zero` by `suc zero`;
* delete a clause or any code line, drop a name from a `using` list and
  duplicate a clause;
* put another definition's right-hand side in a clause and swap the sides
  of `≡`.

Agda ran with the options and include paths of `./x check`. Ag2O ran in all
four evaluator modes. The details are in
[decision 2271](../../../decisions/2271_unreachable_with_clauses.md).

| Outcome | Specifications | Libraries |
| --- | ---: | ---: |
| mutants | 6,615 | 1,691 |
| both reject | 5,357 | 1,278 |
| both accept | 1,224 | 408 |
| Agda rejects, Ag2O accepts | 0 | 0 |
| Agda accepts, Ag2O rejects | 34 | 5 |
| evaluator modes disagree | 0 | 0 |

An earlier run of 2,316 mutants found the only wrong acceptance. A
clause-less `with` over an empty type passed coverage. Agda rejects it with
`MissingWithClauses`, and so does Ag2O since
[decision 2265](../../../decisions/2265_missing_with_clauses.md). After that fix,
no mutant that Agda rejects is accepted.

When both checkers reject a specification mutant, 88% of the errors name
the same line and 97% are within two lines. For library mutants the
figures are 82% and 94%. Most other differences come
from phase order: Agda reports scope errors first and Ag2O reports type
errors first.

The 39 refusals of accepted mutants are conservative:

* 29 duplicate an unreachable `rewrite` clause;
* 4 make an absurd clause unreachable, and are accepted since
  [decision 2277](../../../decisions/2277_unreachable_absurd_clauses.md);
* 4 use the linear quantity `@1`;
* 1 quotes a definition without a type signature inside its own body.

## Time to check

Both checkers ran on a Blacksmith testbox: AMD EPYC, 32 vCPU, 124 GiB,
Ubuntu 24.04. Agda 2.8.0 is the Nix build with `optimise-heavily`.
Ag2O was built with OxCaml 5.4.0+ox and Dune 3.22.2. Each process ran
alone on the machine.

### Each file from source

Every file ran in a fresh copy of its directory, the proof prelude and its
extra include. Its interfaces were removed before each Agda sample, so
both checkers read every repository import from source. Agda still loaded
its own precompiled `Agda.Builtin` interfaces. The samples were three per
file for Agda and ten for Ag2O with `--jobs 1`. The table sums the median
CPU time (user + system) of each file.

| Files | Count | Agda 2.8.0 | Ag2O release | Agda / Ag2O |
| --- | ---: | ---: | ---: | ---: |
| all | 331 | 86.9 s | 15.3 s | 5.7 |
| `lib/natural`, `lib/nat128` | 7 | 8.9 s | 12.8 s | 0.7 |
| all others | 324 | 78.0 s | 2.5 s | 31.5 |

Per file, Agda took 17.9 times as long as Ag2O at the median. The 10th
and 90th percentiles of that ratio are 8.1 and 41.3. Ag2O is slower on
five files, all in `lib/natural` and `lib/nat128`, for example
`natural.agda` at 3.39 s against 2.62 s. Those specifications prove
arithmetic facts about large constants by computation. The largest
speedups are on evaluator and parser specifications. For example,
`semantics/core/eval/eval.agda` took 5.10 s with Agda and 0.097 s with
Ag2O. The default build took 18.95 s in total, against 15.28 s for the
release build. The median coefficient of variation per file was 5% for
Ag2O and 1.5% for Agda.

### Batched, as the self check runs them

These runs used the default Ag2O build with all domains. Agda checked one
index module per directory or library, so each interface was built once.

| Workload | Agda wall | Ag2O wall | Ag2O CPU |
| --- | ---: | ---: | ---: |
| 331 files in 75 directories, one evaluator | 45.0 s | 10.1 s | 21.5 s |
| the same files, all four evaluators | — | 41.9 s | 88.4 s |
| 93 library modules in 12 libraries | 25.7 s | 2.8 s | 12.5 s |

In `agda-oxide/semantics/library` the index module could not import both
`--erased-cubical` and plain modules. That directory uses the sum of its
per-file Agda times, 0.24 s.

### Memory

Over the 331 per-file runs, Ag2O's median peak RSS was 19 MiB against
58 MiB for Agda. Ag2O's maximum was higher, 383 MiB against 206 MiB, and it
reached 600 MiB when checking a directory with all domains.

## Limits

* This shows that Ag2O accepts its own specifications under the options
  Agda uses, and that it rejects broken versions as Agda does. It does not
  show that the OCaml implementation refines those specifications.
* The mutation operators are syntactic and sampled: at most three mutants
  per operator and file (six for line deletion).
* The timings cover fresh checks. A warm Agda session that reuses
  interfaces checks an unchanged file much faster.
* Ag2O is slower than Agda on the natural-number specifications above.

## Data

* [`per_file.csv`](per_file.csv): every sample of the per-file runs. It
  covers Agda, the default Ag2O build and the release Ag2O build.
* [`runs.csv`](runs.csv) has the single-sample runs per configuration,
  with peak RSS. Their configurations are:
  - `agda-ci` and `agda-plain`: Agda with and without `--double-check` and
    `--ignore-interfaces`;
  - `ag2o-1`: one Ag2O domain;
  - `agda-dir`, `ag2o-dir` and `ag2o-dir-4modes`: one process per
    directory;
  - `agda-lib` and `ag2o-lib`: one process per library.

The harness was a scratch Python script, which the repository does not
keep. It copied each directory and timed every process with
`/usr/bin/time -f "%e %U %S %M"` or `getrusage`. It ran these commands:

```sh
agda --no-libraries --safe --without-K -i SRC -i PRELUDE FILE
ag2o check --safe --jobs 1 --include PRELUDE FILE
```
