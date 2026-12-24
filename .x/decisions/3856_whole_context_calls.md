# Calls over the whole context keep their computed image

[Decision 3783](3783_wide_pattern_calls.md) let `assign_pending` solve a pattern
by the name of a deferred call even when the pattern lists every variable of the
context. Nine recorded agda-categories modules then ran out of steps.
`17cefacfb` is the first commit where `EnrichedFunctors` and `Ran` fail, and the
commit before it accepts both.

A sparse pattern discards variables, so keeping the name can avoid copying a
large image. A pattern over the whole context discards nothing. The solution then
held only the name, lost the image that the call shares, and every use of the
metavariable computed it again.

The guard is strict again: `assign_pending` takes only patterns with fewer
arguments than the context has variables. The rest of decision 3783 stays. Turning off
its trials of wide names did not help either module.

3783 had measured one module that failed before and after it, and two that do not
exercise the guard. A change to what solutions hold needs a check of recorded
modules that lie near the step limit.

[Measurements](../bench/history/2026_12_24_whole_context_calls/README.md).
