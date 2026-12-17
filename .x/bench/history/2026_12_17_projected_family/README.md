# Checking a projected family in lossy mode

Compare gc2 (0b40338e6) with ti1 (the projected-family change on
18a49f037, same baseline processor). Both use release OxCaml 5.4.0+ox
on an Apple M5 Pro. Each invocation ran from Cubical f92da774 with
`ag2o check --jobs 1 --include . --diagnostics compact FILE` under
`/usr/bin/time -lp`. Base denotes Algebra/Ring/Ideal/Base and GroupPath
denotes Algebra/Group/GroupPath. All outputs matched within each workload.

The [original series](runs.tsv) includes a host suspension during Base
(681.33 s wall, 16.15 s user). Mean user time rose 11.79% and 1.97%
respectively. In the [reverse-order repeat](repeat.tsv), mean user time
fell 0.25% and 0.75%. Retired instructions rose 0.006% and 0.005% in
the repeat, and mean peak RSS varied by less than 0.01%. Two samples
per build in each series do not establish a speed change.

The [verdicts](controls.tsv) match Agda 2.8.0 with ignored interfaces
and double checking in all four evaluator modes, including after
integration with 2267fb889. The regression in pragmas_inference_modes_test
uses a pair projection for G zero. Reverse swaps the endpoints, explicit
supplies k, visible uses a direct parameter and aliased wraps the field.
Normal disables lossy inference, bad changes the proof body, swap uses l
in place of k, and fixed supplies zero. Basic, reverse and explicit pass
at 2,163, 2,179 and 2,157 steps respectively and report resource
exhaustion one step lower in every mode.
