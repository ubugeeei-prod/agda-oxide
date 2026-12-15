# Count TypeTopology's lambda substitution module

Add the original `PCF/Lambda/Substitution.lagda` to the verified
TypeTopology inventory. This path was absent from the previous
inventory. The replay establishes compatibility for this root and its
imports at the pinned revision `db9692d2733ffa5dca6256b6ad35e61cc53ccce3`.

Ag2O from `ac12a548d` built with pinned OxCaml `5.4.0+ox` checked
121 definitions in reference, cached, native and projection modes.
The four runs had byte-identical summaries and empty diagnostic
streams. The executable SHA-256 was
`12bfa101b97134a18aacd73a187510fd143975034fbe008eeb4c1c1091b7a0c3`.

Run each Ag2O mode in a separate process with the default limits.

```sh
root=.x/fixtures/git/type_topology/source
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$root" "$root/PCF/Lambda/Substitution.lagda"
```

Agda 2.8.0 accepted the byte-identical root and its transitive imports
in a clean export using `--no-libraries --ignore-interfaces
--double-check`, the TypeTopology flags from the
[fixture manifest](../fixtures/manifest.json), and the export's `source`
include directory. The runs used an external 60-second wall guard and
2,560,000 KiB sampled RSS guard. Each run finished below both guards.
See the [added path](../bench/history/2026_12_15_type_topology_substitution/additions.txt)
and [per-run receipts](../bench/history/2026_12_15_type_topology_substitution/replay.tsv).
