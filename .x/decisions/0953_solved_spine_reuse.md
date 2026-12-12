# Leave solved spine results local to the evaluator call

A waiting meta can carry a spine of arguments when a solution arrives.
For an exact prefix of lambdas returning a variable, the result before
forcing depends only on the immutable spine and the current closure.
We tested a 16-entry direct map in cached and native modes, keyed by the
input value and the current solution. The two identities include all
captures and operands. A hit checks depth and forces the selected value
again. A child evaluator starts empty. A projection, surplus argument or
more than 32 arguments prevents insertion. This is a narrow instance of
the stability requirement in Dependent JIT Language Specification v0.1
§§14.5–14.7.

The native Rational check reused 71,195 of 158,125 eligible results.
That saved 0.42% of cumulative allocation, with little change in retired
instructions. Even a small table can retain large caller environments.
Selecting directly from the spine and building only the final environment
for other bodies saved more allocation but did not consistently improve
the two longest checks. Keep the existing evaluator and preserve all
three variants for replay. The results leave open whether a more expensive
closed reduction with cheap dependency checks would repay caching.

[Timings, counts and tests](../bench/history/2026_12_13_evaluator_demand/README.md#resuming-solved-metas)
