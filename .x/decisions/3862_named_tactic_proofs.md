# Keep expensive proofs that tactics build as calls

A ring solver gives its hole a call such as `solve n lhs rhs env refl`. That term
is small, and computing it unfolds the whole normalizer. Cubical's
`Localisation/Base` spent about 24.5 million steps on one `solve!`, although no
later check read the proof.

`unify hole term` now stores the call itself when all of these hold:

- the hole has a path or an equality type,
- the module uses lossy unification or cubical mode, where later stages keep the
  names of calls,
- computing either side takes more than 65,536 steps.

The term is checked at the type of the hole before it is stored, as upstream does.
The hole's own obligation is dropped only when its solution is still the recorded
one and nothing about the hole stayed open. Any later reader still computes the
call.

Polarity counts how a function uses its parameters. It read the solution of every
metavariable, which computed the named proof again for each function around it.
It now counts the uses in the arguments of the call. This can only find more
uses than the computed proof has, so a parameter is never wrongly called unused.

## Tried and rejected

- Delaying every call. Data that a later pattern matches was then computed several
  times: one example went from 263,214 to 8,422,851 steps.
- Delaying in ordinary inference. It keeps no names, so each reader computed the
  proof again: 395,202 to 2,819,824 steps.
- Reading the named proof in polarity. `ZariskiLattice/UniversalProperty` took 38%
  longer.
- A separate field that marks such a solution. One more word per metavariable moved
  a major collection forward and cost up to 2.9% of the instructions in files
  without macros. The mark now shares a field with the one for natural literals.

## Tests

`tc_operations_test.ml` bounds the steps of a slow proof in cubical mode with and
without lossy unification. It checks that a wrong type, an open argument and
different arguments are still rejected, and that data is still computed. Delaying
data, dropping the polarity rule or keeping the hole's obligation makes these tests
fail. No test covers the guard that keeps the obligation when checking the term
left new open metavariables. The guard only does more work.

The polarity case runs with lossy unification only. Ordinary cubical inference
stores that proof without its name.

[Measurements](../bench/history/2026_12_24_named_tactic_proofs/README.md).
