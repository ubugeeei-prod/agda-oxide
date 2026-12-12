# Check every face after the local system becomes available

In Cubical.Foundations.HLevels.Extend, the [use of a final system](0687_nested_face_checks.md)
must determine a missing face before its clauses can be installed.
While comparing the partial elements of Sub on that face, the path
application still waits for the local definition. Treating this as an
immediate mismatch rejects a valid extension.

In the solving fallback for a Cubical postulated type former, first
attempt ordinary typed comparison. If that fails because one side
awaits an unsealed definition, restore the comparison depth and retain
the specialized equation. Substitute endpoints and apply the canonical
proof before saving it. The normal retry must discharge each equation.
Keep ordinary comparisons and datatype arguments strict. Do not defer a
face whose formula is unknown. Resource failures still propagate.

On Agda 2.8.0 with double checking and all four agx modes, one face,
two faces and a system with an inferred endpoint passed. Changing the
single face or either endpoint to false failed. Extend now checks 13
definitions. [Control runs](../bench/history/2026_12_13_late_face_checks/README.md)
compare complete roots. Retrying uses the existing untyped equation
queue. Can retaining the restricted type help other partial elements
whose comparison needs eta after unfolding?
