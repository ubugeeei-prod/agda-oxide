# Keep the independent HoTT-Intro root in both coverage denominators

The [W-types analysis](3533_hott_intro_w_types.md) leaves one independent
root. The [acceptance audit](../bench/history/2026_12_22_agda_acceptance/files.tsv)
timed out on it. Two bounded Agda runs also ended without a verdict.

| Heap limit | Wall seconds | User seconds | Peak RSS in bytes |
| --- | ---: | ---: | ---: |
| 7 GiB | 731.42 | 472.31 | 7,960,576,000 |
| 10 GiB | 1,262.40 | 590.35 | 11,129,159,680 |

Agda reported heap exhaustion in both runs. Other jobs shared the host.
The resident sizes include memory outside the managed heap. These numbers
do not establish the memory required to finish.

For the larger run, export HoTT-Intro at
`58adeebcba674ec5babf2d7790ad9b348f5c03a3` with its library descriptor.
From the export root, use the pinned Agda 2.8.0 (`3d04bac`) on macOS.

```sh
rtk proxy /usr/bin/time -lp agda --no-default-libraries \
  univalent-combinatorics/OEIS-A000001.agda +RTS -M10G -c -F1.4 -RTS
```

The source SHA-256 was
`d15b4837e5edae30459738b4749aa8f5a8ee8b8b9790fa2035e52f9bfd10b12e`.
The export matched the checkout apart from Git metadata and build outputs.
The larger run exited with status 251. Whether Agda accepts this file
remains open. Neither run changes the 33 checked files out of 101.
