# Reserve a scan for later instance arguments

A single captured proof can consume the entire instance scan. The
[first fallback](3578_instance_call_readback.md) collects group members
while reading the evaluated argument. Later arguments can still
expand large proofs during evaluation itself.

Give the clause one more shared instance scan for subsequent solved
arguments on bare variables. Run it only after the first exhausted
probe has gone to readback. This avoids spending both allowances on
the same capture. Only a complete negative answer skips evaluation.
Keep the exact path for nonvariable inputs, a possible group member
and an exhausted reserve. There is no new allowance per argument.

The regression puts a discarded capture before a closed argument
deeper than the readback limit. The final solved argument names a
group member. The previous implementation and a trial that spent the
reserve immediately both exceeded depth 16. With the shared reserve
all four modes collect the final call and restore the depth. The
focused termination tests passed 105 cases. The incremental check
passed 8,780 tests and 475 safe specifications.

See the [control measurements](../bench/history/2026_12_22_later_instance_arguments/README.md).
