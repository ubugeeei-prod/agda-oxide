# Show development phase status without per-file build chatter

Both launchers use the same task program. The terminal view holds the phase
name and counts together on one updating line, and completed phases include
their duration. Color applies to the status glyph. Redirected output defaults
to compact mode for build and check. Testing keeps periodic progress on
redirected streams. Interactive tests also retain timed completion updates in
the terminal history and show the current case on the activity line.

A per-file feature rule produces a machine-readable outcome. Route its
standard output away from the console and let test verification report by
chapter. Dune still reports a failed rule and its error stream. Setting
Dune's global successful-output filter for only one task would change rule
digests when switching between tasks.

On Darwin the pinned OCaml runtime already requests pthreads. The native
Cranelift archive uses that link and stops adding its duplicate `-lpthread`
flag. Other platforms retain their existing native flags.
