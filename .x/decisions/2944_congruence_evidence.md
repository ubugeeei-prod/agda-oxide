# 2944. Use equality evidence before checking a congruence map

In `cong (λ h → h tt) (law tt)`, the proof can reveal a hidden binder
before the map's first written application. Use the existing transport
plan for recognized congruences with fresh endpoints as well as for
type-valued motives. Retain the exclusions on macros and lambda proofs.

The reduced case passes. Replacing the right endpoint by the wrong
function fails upstream and here. The combined checker passed lint and
784 named cases, including the head and rewriting suites. Formatting
of the earlier abstraction changes was corrected separately in 1fd1bec34.
Can other higher-order maps safely use the same endpoint constraints? See the
[measurements](../bench/history/2026_12_21_congruence_evidence/README.md).
