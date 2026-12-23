# Find the executable that runs a shared replay generator

The [arm64 check on daec8fc8d](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/51303776690/job/158486406079)
and a local check could no longer find the reflection generator.
Its helper now belongs to a grouped test stanza in a separate file.
The replay inventory read only single tests from `tests.dune`.

Pass the original rule file and the sibling `*_tests.dune` files through
Dune as explicit inputs. Enumerating the build directory also picked up
a stale copy of the old module list in a local trial. Use the declared
modules for single tests. For a shared helper, require a unique entry
point invoking its run function. This follows the current direct calls.
An indirect registration would need its own ownership evidence.

All ten replay cases passed in the release profile, including a helper
invoked by the second executable of a group and the comparison of the
full generator list with the elaboration sources.
