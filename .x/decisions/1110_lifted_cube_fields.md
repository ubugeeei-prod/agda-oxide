# Preserve a path parameter through a lifted helper

A local function in EilenbergMacLane1.elimGroupoid takes two points,
two paths and two squares as parameters. The [split](0978_inferred_cube_faces.md)
belongs to its caller. Looking for a constructor in the helper's own
clause loses the connection between a parameter and its application.

Retain path domains alongside indexed types during the termination
walk. For a rigid variable with rigid endpoints, require the endpoints
to match the declared ones. On a second interval application open
the family at a fresh coordinate and check the inner endpoints too.
The path head contributes at most equality. The size change graph
still needs a strict decrease from a constructor split. The ordinary
call walk still visits arguments.

Agda 2.8.0 with safe double checking and all four evaluators accepted a
five-definition cube copy and rejected five variants. Two change an
endpoint, one recurses directly on the original cube, one calls the
helper recursively and one returns through the helper to the original
cube. The [module results and controls](../bench/history/2026_12_13_path_helpers/README.md)
cover the two-dimensional case. Higher path dimensions remain open.
