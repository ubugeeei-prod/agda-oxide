# Keep the failing command beside its logs

In [CI run 49472261549](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49472261549/job/152295999899),
the x64 job identified the failed Dune invocation and pointed to
`9127/command_0002.*.log`. The 588 files in verification artifact
`16847652977` contained the child output but no line connecting that command
to those files. The oracle artifact also contained only numbered child logs.

Stream the combined output of the full check and oracle to the job log and
to `check.log` or `oracle.log` at the root of the corresponding archive.
Keep the separate child logs and the existing 30-day uploads on failure.
Select [Bash explicitly](https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax#defaultsrunshell)
so the runner enables `pipefail` and a successful `tee` cannot hide a failed
command.

Local probes ran both workflow steps with a stand-in for `nix`. Each preserved
exit codes 0 and 37 and copied both output streams byte for byte. Making the
log path a directory caused each step to exit 1. Actionlint 1.7.12 passed
with ShellCheck and the four existing Blacksmith labels configured.

Failures before either command starts still require the setup step logs.
