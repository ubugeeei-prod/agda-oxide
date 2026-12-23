# Recheck a local parameter when the kept set changes

The [Kleisli importer](3837_local_structure_arguments.md) leaves three
frozen parameters in the local segment. They were all kept by the
declaration. A freeze by itself does not establish that a parameter
can be ignored by this dependency query.

Pass one frozen local both to the structure and through the method
environment. Keep it, withhold it, then keep it again without changing
the solution count. Check that the middle query declines and that no
assignment or delay escapes. The release suite passed 216 metas cases
and the level differential. All four modes exercised the sequence.
