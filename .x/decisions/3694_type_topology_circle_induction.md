# Check Circle.Induction in TypeTopology

The pinned Circle.Induction module now checks all 170 definitions
in reference, cached, native and projection evaluation. The
[deferred argument comparison](3692_deferred_call_arguments.md)
moved conversion past the first computation rule in decode-encode.
The [dependency test](3693_indexed_result_dependencies.md) avoided
expanding an endpoint while planning a later application.

Count this root once. Agda 2.8.0 accepted the archived source and
all four runs used the default checker limits. Which modules that
import the induction principle also finish on their own?

See the [replay and cumulative inventory](../bench/history/2026_12_23_type_topology_circle_induction/README.md).
