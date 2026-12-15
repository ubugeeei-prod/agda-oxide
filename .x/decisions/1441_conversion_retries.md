# Separate repeated conversion from solver replay

Keep the [completed retry guard](1187_completed_retries.md) and
the [inspection table](1057_lambda_inspection.md) unchanged for now.
The [measurements](../bench/history/2026_12_15_conversion_retries/README.md)
cover the interval immediately following the [sparse solution
work](1424_reopened_variables.md) in Woset Simulation.

## Where the work goes

One ongoing retry pass reaches six equations. Two compare the same
ordered operand graphs at different argument depths. The second
expensive visit accounts for 4.17% of the interval. A rebuilt
right operand prevents an identity hit. A different argument depth
also prevents reuse, since a solving walk can consult the inversion
limit. Proving that a particular read did not depend on that depth
would require more information than the retry key carries today.

One later equation takes 91.66% of the interval. All 32 outer
inspections succeed and none requests solving. A more selective
wake policy cannot remove the work inside that successful traversal.
The largest child checks weak extensionality for an initial segment.
Keep any experiment local to the ordered inspection and retain
replay requests from failed branches.

## Check scope before pricing a hit

A bounded search found recurring graph pairs covering 15,955,248
steps. Requiring the same checking context, sufficient depth and
the same inspection leaves 1,755,016 steps in 23 disjoint calls.
The search spent 29,411,241 graph steps in its private copy. Even a
successful graph comparison cannot authorize skipping an arbitrary
solver action. Cross-inspection reuse also needs evidence that all
relevant reads still hold and that no replay request is lost.

A narrower experiment used the existing lambda checks and protected
one expensive result per bucket from cheaper insertions. Six hits
on protected entries survived a fresh read on a fork. The policy
saved 4.05% of the measured interval. Across the prefix, instructions
fell 0.90% and peak resident bytes rose 3.84%. The number of slots
stayed fixed. A retained closure can still keep an arbitrarily
large reachable graph alive for the remainder of an inspection.
The full input exhausted 100M steps in both runs.

The owner's *Dependent JIT Language Specification v0.1* §§9.3–9.5
distinguishes evidence for a judgement, permission to retry and
permission to reuse. Replacement within a generic table belongs
to ordinary evaluation. Under §14.7 any future EvalJIT program
must preserve the reference conversion contract. RuntimeJIT results
never establish conversion.

## New spine probes

The [follow-up](../bench/history/2026_12_15_conversion_retries/README.md#follow-up-on-stuck-applications)
on `02a3e265` found 230 successful spine tests in 108,460 Inspect
calls. Bypassing these probes and protecting expensive lambda
reads saved 6.42% inside this interval. Restrict any next trial
to a bounded decision about whether to attempt the existing
test. Keep ordinary comparison available on every miss. Compare
on the mutual definitions that motivated this test before changing
admission. The Woset interval alone cannot select a general policy.

## Next experiment

Trace which newly retained closures increase the live graph, and
which useful younger entries they displace. Count distinct reachable
words at the same points in the comparison. For EvalJIT, test whether
observations from repeated openings of the weak extensionality
arguments predict a short sequence of checks that rejects unrelated
calls before walking their captures. Charge observation, construction,
guard misses and fallback. A hit still needs the original ordered
operands and context checks, or independently justified evidence
that a smaller guard suffices.
