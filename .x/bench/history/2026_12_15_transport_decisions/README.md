# Transport decisions

[Decision 1672](../../../decisions/1672_transport_decisions.md) · [Transport](../../../../agda-oxide/semantics/core/eval/eval_transport.ml)

Compare `51eda6bee` with the same checkout changing only
`eval_transport.ml`. Use OxCaml 5.4.0-ox9, Dune 3.22.2, the release
profile and one build job on a shared Apple M5 Pro with macOS 26.4.1.
Compile with the existing `-O3 -zero-alloc-check all` flags.
A consumer checked the revised evaluator against the original inferred
766-line public signature.

## Workloads

Run the existing registrations in the same order in both builds.

- [Evaluation](eval.csv) exercises transport, functions, paths and Glue
  in the four corresponding `eval_*_test` suites. Each pass runs 23 cases.
- [Elaboration](elab.csv) runs the transport families, indexed transport
  and Glue and square suites through the checker. Each pass runs 48 cases
  with both positive and negative examples.

Run fresh processes serially, alternate the first build and discard
a warmup pair. Inside each process run one warmup pass and collect
a full major cycle. Measure CPU time with `Sys.time` and allocation with
`Gc.allocated_bytes` over six evaluation passes or one elaboration pass.
Include setup and assertions. Compare the full suite output on every
pair. Separately compare all 140 evaluator and 128 elaboration test
results with case reporting enabled.

## Results

Report per-pass medians and median changes within 12 pairs.

| Workload | CPU ms before → after | CPU change | Slower pairs | Allocated bytes in either build |
| --- | ---: | ---: | ---: | ---: |
| Evaluation | 32.19 → 32.69 | +4.07% | 9 | 23,812,965.33 |
| Elaboration | 353.74 → 359.49 | +2.84% | 9 | 504,474,824 |

Both workloads were slower in the first series. To distinguish changes
in work from timing variance, [repeat 24 pairs](repeat.csv) with the
same binaries and alternate workloads each round. Use macOS
`/usr/bin/time -lp` for retired instructions and peak resident memory
over the entire process, including startup and warmup. CPU time and
allocation still cover just the measured passes.

| Workload | CPU ms before → after | CPU change | Slower pairs | Instructions | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Evaluation | 31.01 → 31.31 | +1.36% | 15 | −0.008% | +0.46% |
| Elaboration | 346.92 → 342.86 | +0.99% | 13 | +0.044% | −0.21% |

The paired CPU changes were smaller on repetition and still positive.
All 72 pairs produced equal output and identical allocation. The change
in retired instructions was below 0.05% in either direction.

## Application shape and bounds

[Direct checks](boxes.csv) use a unary datatype with one point and
one edge constructor. The carrier has one parameter and a rigid extent.
Vary the result head, argument count, number of actual binders and
number declared for the edge. Check the same answer on each of
100,000 calls to `Eval.is_hit_box` per input. Measure the changes in
remaining steps and allocated bytes around the loop including counter
overhead. Both builds accept the exact path with one or 64 binders,
reject a declared count of 65 before traversal and agree on every
negative case.
