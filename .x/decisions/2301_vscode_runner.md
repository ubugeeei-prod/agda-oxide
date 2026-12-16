# 2301. Keep the VS Code host launcher out of unit discovery

The Website unit job loaded the host launcher as a test suite because
its name ended in _test.ts. The script requires AG2O and downloads a
VS Code host. Rename the launcher to vscode_e2e.ts and update the
explicit e2e command. Keep discovery of script unit tests, including
the zip writer, intact.

With Node 24.22.2 and pnpm 12.25.1 the original unit command failed
without AG2O. The same command now passes 56 cases with seven server
cases skipped when unset, and all 63 with the release checker. Node
also parsed the renamed entry. This check did not launch VS Code.
