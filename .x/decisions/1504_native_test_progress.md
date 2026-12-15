# Show the native test run while it is active

A recorded macOS dev-profile invocation took 222 seconds. The longest native
test action took 215 seconds and the two Dune alias builds already overlapped.
The console reported little when the active command produced no new lines.

Use the same file-backed capture for foreground tests and background checks.
Print the test logs' directory when the foreground run starts. Show elapsed
time while Dune is quiet, then the latest test activity and counts. Keep an
interactive line with a checkpoint every ten seconds and print a redirected
line at most every five seconds. The two log files retain the complete
streams and the failing case remains visible in the error excerpt.

Scan each output chunk by lines and parse numbers only in summary lines.
Five alternating pinned-compiler runs processed the same 846,194-byte native
log twenty times and produced identical summaries. The median for all twenty
passes went from 148 to 38 ms, and allocations fell from 219 to 43 MB. This
measures rendering input processing. The Dune targets and test cases are
unchanged.
