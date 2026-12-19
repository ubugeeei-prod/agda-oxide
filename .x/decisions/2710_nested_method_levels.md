# 2710. Rank nested function methods with open level indices

An instance for a function takes another instance under a hidden
argument. Its method level belongs to the outer context. The trial
can leave two joins pending, one for the carrier and another for
the method level. This prevented overlap resolution and left the
eliminator's lambda without a domain.

Extend the [carrier check](2651_function_carrier_overlap.md) to one
unguarded index equation with an optional carrier equation. Require
a level index, a function class with a relevant carrier, the outer
context as an exact prefix and a join of outer variables and newer
open holes applied to the full context. Compare the equation with
the actual indices. Only use this information for ranking. The
winner still has to check every argument and equation on commit.

Agda 2.8.0 and the checker accept nested function application and
composition through three boxes. Removing the overlap annotation
keeps the choice ambiguous. Returning the intermediate argument
still fails the result type check. See the
[measurements](../bench/history/2026_12_19_cubical_mini_nested_methods/README.md).
