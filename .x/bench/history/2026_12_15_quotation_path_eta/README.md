# Quotation of an inferred path

Compare `51eda6bee` with the local quotation worker and `Core.spine4`.
Build with one Dune job on arm64 macOS, Apple M5 Pro, OxCaml 5.4.0+ox.

## Checking an imported module

Use the manifest's Cubical v0.9 at
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`. Run
`ag2o check --jobs 1 --include ROOT ROOT/Cubical/Foundations/Path.agda`
under `/usr/bin/time -lp` in a separate process for each sample.
Both binaries produced identical output with 85 definitions each time.
Exclude one warmup per binary, then compare ten interleaved pairs.

| Median | Original | Local worker |
| --- | ---: | ---: |
| Wall seconds | 0.21 | 0.19 |
| User seconds | 0.15 | 0.15 |
| Peak resident bytes | 35,733,504 | 35,700,736 |
| Retired instructions | 1,087,841,808 | 1,090,017,857.5 |

Median retired instructions rose 0.20%. Five pairs ran faster, four
tied and one ran slower. These short process measurements include
import loading and checking on a shared machine.

## Generated projection

Use the new case in `quotation_context_test.ml` for both builds.
For an allocation probe, insert the following just before the first
`accepts` in that case, then run `quotation_test.exe` four times per
binary in the order original, worker, original, worker, worker,
original, worker, original.

```ocaml
let source = Source.of_string (generated "Family p") in
let run () =
  let checked = Result.get_ok (Check.run source) in
  (Check.declarations checked, Check.remaining_steps checked)
in
let expected = run () in
Gc.full_major ();
let before = Gc.allocated_bytes () in
for _ = 1 to 100 do
  assert (run () = expected)
done;
let allocated = Gc.allocated_bytes () -. before in
let count, remaining = expected in
Printf.eprintf "probe %d %d %.0f\n%!" count remaining allocated;
```

All four runs per build gave eight declarations and 99,995,601
remaining steps. Every original batch allocated 623,644,080 bytes.
Every local-worker batch allocated 623,608,080 bytes, saving 360
bytes per check. The probe covers the full in-memory check with
a reused source. The compiler checks the local view's allocation
contract separately.

[Raw samples](samples.csv) · [Decision](../../../decisions/1828_quotation_path_eta.md)
