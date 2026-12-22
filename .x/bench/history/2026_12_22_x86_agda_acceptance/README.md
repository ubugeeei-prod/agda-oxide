# x86-agda package coverage

| Measure | Checked | Rate |
| --- | ---: | ---: |
| All pinned roots | 5 / 10 | 50% |
| Roots accepted by Agda 2.8.0 | 5 / 5 | 100% |

Agda rejects two roots on the irrelevant variable in Container.Path,
two on the missing Text.Printf import and one on the syntax in Talk.
The [results](results.tsv) give each first error. The four ag2o
outputs and exit codes matched per root. For Container.Path and
X86.Typed, ag2o stops earlier on binder syntax. Neither counts.

Export the tracked src trees from x86_agda at
`f8fb86c255ef1e8f352bc398bf5ee08349fcc6c9` and agda_prelude at
`4230566d3ae229b6a00258587651ac7bfd38d088`. Compare every root
with the checkout. Run Agda in the export parent and release ag2o
at `63b6ee1a1` from the repository root. The manifest lists no flags,
so its explicit roots also give the run without flags.

```sh
rtk proxy agda --no-libraries -i x86_agda/src -i agda_prelude/src "x86_agda/$root"
dir=.x/fixtures/git
rtk proxy ag2o check --no-libraries --jobs 1 --eval-mode "$mode" \
  --diagnostics compact --include "$dir/x86_agda/src" \
  --include "$dir/agda_prelude/src" "$dir/x86_agda/$root"
```

Use reference, cached, native and projection. Recheck every Agda
failure in two fresh exports. Put only x86.agda-lib in the first
and only x86-agda.agda-lib in the second. Both include src and
depend on agda-prelude. Include its original descriptor and put
its absolute path in a file named libraries beside both projects.
Run from x86_agda, reusing dependency interfaces within each export.

```sh
rtk proxy agda --no-default-libraries --library-file=../libraries "$root"
```

Both descriptors produced the same first error as the explicit roots.
A dash denotes a successful root that needed no further check.
