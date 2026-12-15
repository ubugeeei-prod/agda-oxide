# Reserve a fresh verifier log directory on PID reuse

At `19627c030`, a verifier that inherited a previous run's PID also inherited
its log paths. With a populated PID directory, `verify self` overwrote
`command_0001.log` and `verify native` overwrote both streams of command 5.
Each printed a directory containing the previous run's `command_0087.log`.

Reserve `.tools/check_logs/<pid>` with one directory creation attempt. On
`EEXIST`, use `Filename.temp_dir` to create a fresh sibling prefixed with
`<pid>_`, with the same requested permissions. Keep the directory and
counter together for the active process and workspace. Only the shared
parents can be reused. No directory scan or removal of old logs is needed.

Use the printed path or `Logged_command.log_directory ()` to find this run.
Command failure excerpts, foreground native output and verification summaries
all use the reserved path. CI still collects the entire `.tools/check_logs/`
tree. The dashboard's latest full report remains at `verification.json`
under that root.

The regression case failed on the old implementation. The 155 cases under
`.x/verify` passed with the pinned OxCaml compiler. In separate workspaces
with pre-existing logs and a stand-in for Dune, both successful and failed
`self` and `native` invocations preserved the old bytes and identified the
new logs. The Agda model covers numbering and exit status. Filesystem
reservation is covered by executable tests.
