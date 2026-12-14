# Cubical declaration profiles

Use 23f1343c and Cubical f92da774 with
`ag2o check --jobs 1 --diagnostics compact --include "$ROOT" "$ROOT/<file>"`
for each original file in a fresh process. The reference checker SHA-256
was `91860acb10768916c10e0101eb7bd1e0069fec92cb0c0a75440dd873fc445d50`.
The diagnostic builds used the same sources with private counters in
`Term.tick`, `Term.charge` and `Term.enter`.

## Default limits

| File below Cubical | Observation |
| --- | --- |
| Tactics/NatSolver/Examples.agda | 25 definitions |
| Tactics/MonoidSolver/Examples.agda | 28 definitions |
| Tactics/CommRingSolver/Examples.agda | Resource budget exhausted |
| Algebra/Ring/Base.agda | No steps left at GroupPath.coh-coh |
| Data/Nat/Root.agda | Depth 20,000 at ³√2Digits, 92,977,987 steps left |
| Categories/DistLatticeSheaf/Base.agda | No steps left at cc∧Suc-coneOutCommutes |
| Data/Quiver/Reachability.agda | No steps left at bound |

The first two files were already counted. The commutative ring
examples import the ring library. Checking the latter alone still
stopped in its dependency on GroupPath. For the numeric root, the
depth failure agrees with the
[earlier operand diagnosis](../../../decisions/1329_threaded_proof_operands.md).

The last two rows used the diagnostic build. Reading the latest global
name, token origin and meta count every ten million steps when
`Term.tick` reached that value gave these observations.

| Module | Observed remaining steps (millions) | Latest global | Origin | Meta count |
| --- | --- | --- | ---: | ---: |
| Sheaf | 80, 60, 40, 30 | cc∧Suc-coneOutCommutes | 5653 | 121318 |
| Sheaf | 10, 0 | cc∧Suc-coneOutCommutes | 6633 | 121884 |
| Quiver | 50, 40, 30, 20, 10, 0 | bound | 3678 | 103445 |

## Attribution

For finer attribution rerun the last two modules with
`--max-steps 56000000`, recording the stack at each multiple of 2²¹
steps remaining or when a bulk charge crosses it. The
[samples](samples.csv) retain the observations within these two
declarations. A one indicates that the named function occurred on
the stack. A zero indicates absence in the captured frames, up to
160 for ordinary steps and 190 for bulk charges. The name in each
row is the last global created. The stack provides the attribution.

The Quiver stacks include `Definitions.infer_definition`,
`Heads.check_implicit`, `Session.unify`, `Unify.assign` at line 5669
and `Rename.rename_with`. Two isolated trials used the default budget.
One substituted an explicit identity map in the memoized sparse
renaming path for full contexts of at most 256 variables. The other
made nonempty flexible and blocked spines eligible for the existing
guarded full-solution quotation. Both exhausted the budget. Neither
change was retained. See [decision 1414](../../../decisions/1414_cubical_limits.md).
