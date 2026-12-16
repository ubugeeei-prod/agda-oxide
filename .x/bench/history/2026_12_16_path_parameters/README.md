# Keeping named calls in inferred path parameters

Compare depthfinal (16f06134f0df07ad67a6bb27a136ed990c294ebe)
and pathcall (the same sources with [decision 2261](../../../decisions/2261_path_parameters.md)).
Follow the [previous protocol](../2026_12_16_inspection_depth/README.md)
for the release build, one-job command, Cubical f92da774 and both
reductions of GroupPath. The host was a shared Apple M5 Pro running
other builds and checks. [Process samples](runs.tsv) are ordered ABBA.

## Results

For each accepted control all four stdout streams agree byte for byte.
Compare the arithmetic means of two runs per build. In particular the
gp158 wall and CPU regressions in this run far exceed the change in
instruction count. These samples do not establish a general speedup.

| Input | Instructions | Peak RSS | User CPU | Wall |
| --- | ---: | ---: | ---: | ---: |
| gp158 | +0.22% | +0.05% | +22.49% | +28.39% |
| Sigma | +0.15% | +0.02% | 0.00% | +3.69% |
| OrderedPair | −0.04% | −0.07% | −7.50% | −10.04% |
| Sum | −0.01% | −0.11% | −5.46% | −1.85% |

The gpHom reduction containing pre-PathPGroupHom goes from budget
exhaustion to 63 checked definitions on both runs at 100 million
steps. The completed checks use 6.67% more peak RSS and 4.93% more
instructions than the two incomplete checks.

With --max-steps 290000000 on the complete, unmodified
Cubical/Algebra/Group/GroupPath.agda, pathcall checks 127 definitions.
One run took 21.21 s wall and 20.39 s user, retired 265,589,406,494
instructions and used 1,143,734,272 bytes of peak RSS. This diagnostic
run does not count toward coverage.

## Smaller input

Check the Branches example from expression_arguments_test.ml with
one job. Search for the smallest successful --max-steps, also testing
one less. All four evaluation modes agree on 1,702 steps before
and 1,191 after. The return line of at in the HIR dump shrinks from
655,412 bytes to 132, including indentation and newline. Agda 2.8.0
accepts this example and the Points example and rejects substitution
of i1 for i0 in the boundary test. Both checkers reject that mutation.

## Controls

On a [repeat with the build order reversed](recheck.tsv), gp158
showed −0.41% user CPU, −0.40% wall time, +0.11% peak RSS and under
0.01% change in retired instructions. Both sets of samples are retained.

Run the [22 accepted files with lossy inference](controls.txt)
individually with fresh budgets. Passing all 22 paths to one command
shares its budget across roots. Both builds exhaust that combined
budget on OperationsNat after 11 matching outputs.
With a fresh process for each file, both builds accept all 22 paths
and report identical declaration counts. The full GroupPath module
still reports Resource at the default limit.
