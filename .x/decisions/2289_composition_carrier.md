# 2289. Force the record type when projecting a homogeneous composition

The evaluator checks a composition at its forced carrier but keeps the
original arguments when the face is neutral. Reading a projection later
used the raw carrier, so a retained call or a solved metavariable could
hide the record. This left the first field stuck in the path at
[Group.Base line 207](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Homotopy/Group/Base.agda#L207).

Force the carrier at projection time. Apply the existing field rules
only for a visible record with matching parameters and projection.
Keep the original spine for an unresolved carrier. Capture, rewriting
and sealed type guards remain in force.

The evaluator regression failed on the retained call before the change.
It compares the direct record with a retained call and a solved goal,
checks the unresolved case stays neutral and checks depth restoration
in four modes. The existing six 100,000-iteration allocation controls
each measured 80 bytes.

For an independent check, take the imports from the
[earlier reduction](../bench/history/2026_12_16_successor_fields/README.md),
then lines 187–229 of Group.Base. Write zero instead of the overloaded
literal 0 in the first local lemma's type. The old checker rejected
the endpoint at i1. Agda 2.8.0 and all four modes now accept the seven
definitions. The original literal still needs instance resolution
before the local split. The [timings](../bench/history/2026_12_16_composition_carrier/README.md)
use controls that both checkers accept.
