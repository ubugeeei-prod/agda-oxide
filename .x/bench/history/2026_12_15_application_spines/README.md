# Fixed application view

On macOS arm64 with pinned OxCaml 5.4.0+ox, compare dc399021a with the
new view and numeral projection rule. Both dev builds ran the same 252
unification cases in eight alternating pairs under /usr/bin/time -lp.
The [full suite samples](four.csv) show a median paired instruction
change of +0.054%, elapsed time −0.05%, peak footprint +0.26%. Four
pairs ran slower on this shared machine. These are suite measurements.
The compiler separately checks the view's zero heap allocation contract.

For the evaluator, 51eda6bee already contains the shared view. Compare
that build with the three path consumers using the original 140 cases.
The [per-case allocated bytes](eval_allocation.csv) from a temporary
driver running a full collection before each case agree in two runs
per binary (123,296,944 bytes). All six 100,000-iteration controls still
report 80 bytes each. The [16 alternating pairs](eval.csv) with the
normal test driver have a median paired elapsed change of +4.30%, user
CPU +5.01%, instructions +0.017%, and peak footprint −0.39%. Nine pairs
were slower. The measurements share a host with other builds.
