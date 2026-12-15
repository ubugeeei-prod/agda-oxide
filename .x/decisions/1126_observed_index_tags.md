# Observe a constructor across index transport

In Cubical.Relation.Binary.Order.QuosetReasoning the step for
equality transports a comparison between objects. The steps for
weak and strict inequalities inspect that comparison and construct
another one. Finally Is<? constructs a decision. Dec→Bool needs
only the decision's tag to expose the type of the implicit proof.

Agda 2.8.0 with `-v tc.cover.trxcon:20` generates clauses for the
index transports on the way through these splits. In the two-index
example in [the elaboration tests](../../agda-oxide/semantics/elab/driver/elab_test.ml),
a split can observe the tag even though the transported value does
not reduce directly to its original constructor. Even the payload
of a constructor at a fixed abstract type can retain transports.

## Rule

Require a known source point behind transport at zero extent.
Open the family at a fresh point. Check that its head is a visible
ordinary datatype in Set and its parameters ignore the point.
All constructors must directly return the same datatype on their
first two fields in order. These are the two indices.

Trace the first split of a checked function on its newest binder.
An intermediate function can have one further argument. Check the
result head on neutral inputs and require a saturated constructor
in the selected branch. Propagate its identity, never its payload.
The final split must return a closed enumeration and select a
nullary point. Accept only visible definitions without rewriting
or operand capture. Leave other cases on the existing stuck path.

Limit the trace to 32 steps, the data to 32 constructors per type
and the checked trees and telescopes to 64 binders per walk. The
usual fuel and depth limits still apply. Look for the source
constructor before inspecting codomains and opening lines. On an
unknown source even two branches with identical output heads
must wait.

The [control and measurements](../bench/history/2026_12_13_index_tags/README.md)
include both the earlier inspection order and the one retained here.
General transport of fields and computing through moving result
heads remain open.
