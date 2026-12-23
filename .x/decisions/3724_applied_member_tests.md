# Group module application tests by the kind of copy

After 9f0eb7cb8 keep the existing tests for the parent's final
instance parameter and copied syntax alongside applied_instances.
The re-export through a short name, an alias or an unapplied
module exercises applied_members. Keep all three cases in the
same position in the applied modules suite.

The release build passed 60 cases and the module system
differential. No package count changes.
