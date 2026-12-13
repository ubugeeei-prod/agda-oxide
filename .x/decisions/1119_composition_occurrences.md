# Track occurrences through composition and generated systems

Torus.Base uses path composition in the boundary of a higher
constructor. Follow Agda's positivity trace for homogeneous
composition. The carrier, sides and base are strictly positive.
For internal path application, ignore the kernel's extra level and
family and keep the path head positive.

Recognize the generated two-clause system by its erased level and
lambda shape. Visit both bodies at their enclosing polarity and keep
the face conditions mixed. An explicit partial union retains its real
level and ordinary argument analysis. Agda 2.8.0 with double checking
and all four evaluators agree on both versions of the wall example.
The positivity suite also covers negative occurrences in a path family.

Torus.Base advances from line 104 to line 134. Computing dependent
motives across a composition remains open. A trial that also accepted
an equality rejected by Agda was discarded.

Repeat the [composition workload](1117_composition_projections.md#matched-work)
with the path argument order change before and after these occurrence
rules. Both builds checked 757 definitions. The medians of
[eight alternating pairs](../bench/history/2026_12_13_bouquet/positivity.csv)
show a small instruction and peak memory increase.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.06 | 0.05 | 25,223,168 | 500,898,833.5 |
| After | 0.055 | 0.05 | 25,247,744 | 501,379,715 |
