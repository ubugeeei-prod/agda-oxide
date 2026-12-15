# Fixed application view

On macOS arm64 with pinned OxCaml 5.4.0+ox, compare dc399021a with the
new view and numeral projection rule. Both dev builds ran the same 252
unification cases in eight alternating pairs under /usr/bin/time -lp.
The [full suite samples](four.csv) show a median paired instruction
change of +0.054%, elapsed time −0.05%, peak footprint +0.26%. Four
pairs ran slower on this shared machine. These are suite measurements.
The compiler separately checks the view's zero heap allocation contract.
