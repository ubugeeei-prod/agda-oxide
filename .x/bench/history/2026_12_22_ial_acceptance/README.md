# Iowa Agda Library coverage

| Measure | Checked | Rate |
| --- | ---: | ---: |
| All pinned files | 79 / 91 | 86.81% |
| Files accepted by Agda 2.8.0 | 79 / 79 | 100% |

The [twelve exclusions](results.tsv) comprise five termination
failures through Braun trees, four missing parser dependencies,
two mismatched module paths and one interaction hole. Those are
the reasons with the explicit include roots. The project descriptors
both reject the four Huffman module names before following imports.

Use three fresh exports of all tracked Agda sources at
`f3f0261904577e930bd7646934f756679a6cbba6`. Compare the twelve roots
with the checkout. Include only ial.agda-lib in the first export
and only .agda-lib in the second. Both specify the current directory.
Use the first command from each of these exports. In the third,
use the second command. The manifest specifies no flags, so the
explicit command covers both manifest configurations.

```sh
rtk proxy agda --no-default-libraries "$root"
rtk proxy agda --no-libraries -i . -i huffman "$root"
```

Compare the [previous 79 acceptances](../2026_12_17_ial_huffman/README.md)
with the [current inventory](../2026_12_22_cast_deterministic/current.txt).
The same paths passed together at `63b6ee1a1` in reference, cached,
native and projection mode. Each run printed 79 checks with identical
output. The [per-file comparison](../2026_12_22_ial_remaining/results.tsv)
covers the remaining inputs.

```sh
dir=.x/fixtures/git/ial
rtk proxy ag2o check --no-libraries --jobs 1 --eval-mode "$mode" \
  --diagnostics compact --include "$dir" --include "$dir/huffman" "$@"
```
