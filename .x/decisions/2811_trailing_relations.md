# 2811. Use the domain of a trailing relation section

In `subst (_ <_) p q` the explicit relation can determine the
carrier of the path. Waiting for that carrier before checking the
section left the written hole unsolved and blocked instance search
on the transported proof.

Inspect a global operator's evaluated type through two explicit
binders at distinct fresh levels. When it returns a sort, check the
trailing section immediately with the ordinary checker. This also
handles relation aliases. Keep the old waiting rule for leading
sections and operators with hidden or instance parameters.

The regression uses an opaque order and an instance for its diagonal.
Agda 2.8.0 and the processor accept transport to the diagonal and
reject transport to an unrelated index with no matching instance. See the
[control](../bench/history/2026_12_19_trailing_relations/README.md).
