# Remaining Iowa Agda Library checks

Compare every missing file from the [pinned inventory](../2026_12_22_cast_deterministic/README.md)
with the tracked Agda sources at `f3f0261904577e930bd7646934f756679a6cbba6`.
Match each input byte for byte. Run the following in a fresh export
of the tracked `*.agda` files, reusing dependency interfaces within
the export. This omits the two competing descriptors, neither of
which supplies flags. Both include the current directory.

```sh
rtk proxy agda --no-default-libraries -i . -i huffman "$root"
```

Run release ag2o at `f6f84b104` on the checkout with library discovery
disabled as in the [corpus comparison](../../../decisions/2403_ial_huffman.md).
Use reference, cached, native and projection in turn.

```sh
dir=.x/fixtures/git/ial
rtk proxy ag2o check --no-libraries --jobs 1 --eval-mode "$mode" \
  --diagnostics compact --include "$dir" --include "$dir/huffman" "$dir/$root"
```

All four runs per root agreed on exit code and diagnostic bytes.
The [table](results.tsv) gives the first error relative to the
fixture. Five files depend on the failing Braun tree check, including
the tree itself. Four require the missing parser or parse tree. Two
module names do not resolve to their files. One root contains an
unsolved goal. Agda distinguishes the wrong source for `int` from a
missing module. Both receive the same diagnostic class in ag2o.

These 12 files are disjoint from the [previous 137](../2026_12_22_cart_cube_remaining/README.md#upper-bound-with-unchanged-inputs).
At least 149 of 12,343 roots cannot count as successful under the
current criteria. That gives an upper bound of **12,194 / 12,343
(98.79%)**. No counts or settings changed.
