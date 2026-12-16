# Successor splits in path fields

[Decision 2286](../../../decisions/2286_successor_fields.md) changes the
cases inspected during endpoint checking. The [raw runs](runs.tsv)
compare the release checkers at 89dea23af (aplatest) and 0915cb2fc with
the change (split5). Only coverage documentation changed between those
baselines. The tests here precede the separate change to per-module fuel.

Each invocation used a fresh process on the shared M5 Pro, the pinned
OxCaml compiler, default limits and mode, and
`check --diagnostics compact --jobs 1 --include . --include CUBICAL INPUT`.
The two builds ran in ABBA order under `/usr/bin/time -lp`. All exits
were zero and stdout was byte-identical within each input.

* Prefix contains lines 3–35, 44 and 136–165 of
  [Group.Base](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Homotopy/Group/Base.agda),
  under `module Prefix where` with safe, cubical, guardedness,
  no-import-sorts and lossy-unification options. Both builds checked
  four definitions. Mean wall time fell 13.50%, user CPU fell 8.84%,
  instructions fell 0.06% and peak RSS rose 0.13%.
* Single repeats the positive forward test in
  [the regression](../../../../agda-oxide/semantics/elab/clauses/copatterns_path_fields_test.ml)
  128 times as single0 through single127. Parameterize R by n, replace
  Nat in fst with D n where D zero = Bool and D (suc n) = Nat, and give
  flat an implicit n. Use one successor branch and apply both sides of
  the zero clause to j. The checker counted 393 definitions. Mean wall
  time rose from 25 to 45 ms, user CPU stayed at 20 ms, peak RSS was
  unchanged and instructions rose 7.87%. One candidate run took 60 ms
  and retired 284M instructions, versus 245–246M in the other three.

The short control and overlapping wall times do not establish a speedup.
Extending Prefix through line 178 with the name End exercises the
new case. It fails on the old build and now checks ten definitions.
