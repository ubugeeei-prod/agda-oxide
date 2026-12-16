# Inference before path macro execution

[Decision 2320](../../../decisions/2320_path_macro_operands.md) compares
7b9650d05 (mbase) with the same sources plus the operand planner change
(macro1). Each [sample](runs.tsv) used a separate release process with
pinned OxCaml on a shared Apple M5 Pro. From Cubical f92da774, run
`ag2o check --jobs 1 --include . --diagnostics compact FILE` with
`Cubical/Tactics/NatSolver/Examples.agda` and
`Cubical/Algebra/Group/GroupPath.agda`.

| Input | Definitions | Wall | User | Peak RSS | Instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Examples | 25 | −0.41% | −1.26% | −0.24% | −0.16% |
| GroupPath | 127 | −14.45% | −1.00% | −0.91% | −0.28% |

These are changes in the means of two observations per binary in
opposite order. Standard output matched byte for byte. The wall times
vary with host activity and do not establish a speedup. The failing
ideal proof is excluded from these timings because the checks stop
at different points.
