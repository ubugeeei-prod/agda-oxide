# 2785. Use the explicit receiver of an overloaded bound copy

Inside a local declaration, opening a record on a variable copies its
projection with the receiver already in the surrounding telescope.
When that field is overloaded, selecting the copy for a postfix use
can supply the receiver twice. Recover the original receiver position
from the recorded field origin for a bound copy. Require the receiver
to occupy the last slot of the supplied prefix and continue respecting
the projection-like restriction. A bare identifier retains its prefix.

In a test opening Poset P and Category, Agda 2.8.0 and the release
checker agree that Q .Ob gives the field of Q and reject the equality
with the field of P. More general substitutions where the receiver
precedes other local parameters are outside this change.

See the [package check and control](../bench/history/2026_12_19_cubical_mini_order_category/README.md).
