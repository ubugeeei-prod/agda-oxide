# 1261. Trace sparse solution expansion in logrel-mltt

## Decision

Keep the existing readback policy and checking limits for now. Count
`Definition.Conversion.FullReduction` as unchecked. A bounded trial
showed that sharing syntax in the renamer alone still leaves the next
evaluation exposed to an exponential expansion.

## Isolating the clause

[1259](1259_polarity_saturation.md) let checking proceed past an
import that previously exhausted the step budget. Copy prefixes of the
pinned `.x/fixtures/git/logrel_mltt/Definition/Conversion/FullReduction.agda`
to a scratch directory, changing only the module name to match each
file. Use the default limits, `check --jobs 1 --diagnostics compact`
and include the scratch directory, the fixture root and
`.x/fixtures/git/standard_library/src`. Use an external memory guard
before running the longer prefixes. These measurements sampled RSS
at roughly 50 ms intervals and stopped the 174-line probes above
955,000 KiB. Samples can overshoot the cancellation threshold.

| Last line | Build | Max sampled RSS (KiB) | Result |
| ---: | --- | ---: | --- |
| 54 | 01b64aca | 580,512 | Step budget exhausted |
| 54 | 1259 | 654,032 | Checked 20 definitions |
| 141 | 1259 | 632,896 | Missing clauses |
| 155 | 1259 | 639,248 | Missing Σ-η clause |
| 174 | 1259 | 969,968 | Cancelled |
| 174 | 1259 with experimental sparse sharing | 966,784 | Cancelled |

The first two rows show why the longer prefixes exercise new work.
The larger prefixes add cases of `fullRedTermConv↓`. The Σ-η case
contains nested let bindings and is enough to trigger rapid growth.

A stack sample during that growth showed
`Expression.resolve_written_constructor` equating a deferred placeholder
with the evaluated constructor. `Unify.assign` read back its solution
via `Rename.rename_pattern` with a sparse inverse. In a separate
instrumented run two such reads each passed one million visits to
`rename_with`. Between visits 250,000 and 1,000,000 the remaining step
count dropped by just 2,070 in each read. Extending
`Eval.Recent` to ordinary sparse reads outside operand capture and
rewriting moved the sampled work to `Eval.eval_application_from`.
The cancellations establish neither completion nor a type error.

## Small independent reproduction

The following native probe uses the shared binary value from
`rename_test.ml` with an ordinary state. Each new parent points to
the previous child twice. Measure each call separately using
`Gc.allocated_bytes` and compare `Term.remaining_steps` across both.

```ocaml
let rec repeat n =
  if n = 0 then Term.VRigid (1, [])
  else
    let child = repeat (n - 1) in
    Term.VCon (Term.erased, [ child; child ])

let probe n =
  let st = Term.create () in
  let meta = Term.fresh_meta st in
  let value = repeat n in
  let body = Rename.rename st meta 1 2 [ (1, 0) ] value in
  let reopened = Eval.eval st [ Term.VRigid (1, []) ] body in
  assert (value = reopened)
```

With the pinned OxCaml compiler and `-O3` the equality held in all
runs. The table reports allocated bytes, including the measurement
overhead. Evaluation allocated the same amount in both builds.

| Depth | Ordinary rename | Experimental rename | Reopen |
| ---: | ---: | ---: | ---: |
| 12 | 327,696 | 327,752 | 393,200 |
| 14 | 1,310,736 | 532,880 | 1,572,848 |
| 16 | 5,242,896 | 533,136 | 6,291,440 |
| 18 | 20,971,536 | 533,120 | 25,165,808 |

The ordinary path consumed zero steps at each depth. The experimental
path charged 0, 2, 5 and 8 steps for reuse. The plain constructor
application evaluator visits both occurrences even when the two
operands are physically identical.

## Next experiment

Test sharing across both stages. First keep completed sparse reads
private to a single inverse, target and binder level. Then evaluate
identical constructor operands once in the same environment, retaining
both field positions. Exclude rewriting and operand capture. Cover
escaping variables, cyclic solutions, shadowing and resource failures.
Adjacent duplicate fields are only a small control. Recheck the Σ-η
prefix under the same guard to find sharing across distinct branches.

An alternative is to charge traversal of the represented syntax tree,
including subsequent uses of shared subtrees. This would change step
accounting for existing successful checks and requires a separate
compatibility assessment.
