# Preserve partial LSP benchmark evidence separately

The LSP collector writes metadata before launching the benchmark and saves
the raw CSV before validating its rows. The original success-only upload
skipped both files if the collector rejected a sample.

Keep the benchmark command and the successful `lsp-io-<sha>` upload intact.
When the recording step fails, retain its output directory for 30 days as
`failed-lsp-io-<sha>-<attempt>`. Use the step outcome because even a complete
set of files can accompany a failed job summary write. An earlier setup
failure skips this upload. If recording fails before writing metadata, the
upload warns and the job log remains the diagnostic source.

Replayed the unchanged Node 24.22.2 collector locally with stand-ins for the
native executables. A failing process left metadata alone. Empty output and
a row with zero wall time each left metadata and the rejected CSV. An
unwritable step summary left all three files. All four cases exited 1.
Replaying the 217 samples from [run 49483284660](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49483284660)
preserved the raw CSV and all seven summary rows. The local probes checked
the files available for upload without publishing failed data.
