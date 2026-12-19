# 2839. Compare path constructors under blocked recursors

In WhiteheadsLemma at 128 a set truncation map passes the constructor
squash₂ directly to rec. The isomorphism passes isSetSetTrunc, a named
function forwarding all four arguments to squash₂. With all hidden
arguments written out, the path family matched and the first endpoint
still failed at the recursor's proof argument.

Open up to 32 missing explicit, relevant fields at successive fresh
levels on both sides. Compare the applications only at the visible
datatype or at a path where the function computes the same constructor.
Keep the ordinary comparison of every argument. A different constructor
or the reverse of the swapped square fails the endpoint test. The
comparison leaves hidden and erased binders outside this rule. See the
[control](../bench/history/2026_12_20_cubical_path_constructor_fields/README.md).
