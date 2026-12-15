# Record parameter erasure

[Decision 1900](../../../decisions/1900_record_parameter_erasure.md)

## Package coverage

The [previous 3,410 paths](../2026_12_15_telescope_instance_constraints/README.md)
and [five additions](additions.txt) give **3,415 of 9,424** distinct
manifest paths across 47 projects after `LC_ALL=C sort -u`. At a66b4b09c,
each of the four evaluators agrees on all 39 roots, including the same
diagnostics for 34 failures. Scope e12c62a9 reaches 4 of 14 and Agda Core
0c2d2cf3 reaches 1 of 25. Utils.List also needs the erased arrow traversal
from 3f3e39e47. The dependency is agda2hs abc5e129.

Run each original separately with `ag2o check --jobs 1 --diagnostics compact
--eval-mode MODE --include SCOPE/src --include AGDA2HS/lib/base FILE`.
For Agda Core prepend `--include AGDA_CORE/src` to the include list.
All checked files retain their library flags. The next shared failure in
32 roots is Scope.Core at 66:7. Two more files stop at a semicolon
following the record directive `pattern`.

For Agda 2.8.0 list the absolute paths to `lib/base/base.agda-lib`,
`scope.agda-lib` and `core.agda-lib` in a library file. Run
`agda --library-file=LIBRARIES --no-default-libraries FILE` from each
package root. All five originals pass. With the additional
`--double-check` the four utilities pass and Prelude's dependency
Haskell.Law.List reports SplitError.UnificationStuck at 43:1.

## Regression measurement

Run the 103 originals listed in the [agda2hs manifest](../2026_12_13_package_coverage_014ef8eb/agda2hs.json)
in file order as one CLI invocation with `check --jobs 1 --diagnostics compact`.
Include the fixture's `lib/base` and `lib/containers/agda`. Both executables
were built with the workspace OxCaml dev profile on 3bc928bbb, differing
only in the options and record changes. All 12 runs exited successfully
and matched the same 103 lines of output byte for byte.

[Six alternating pairs](samples.csv) measured with macOS `/usr/bin/time -lp`
on a shared host gave mean wall time 4.375 → 3.965 s, user CPU 3.740 →
3.532 s, maximum RSS 64.78 → 58.89 MB and retired instructions
31.93 → 31.87 billion. The third pair took 0.65 s longer and retired
more instructions. The ranges overlap and scheduling varied considerably.

## Record section correction

[Decision 1902](../../../decisions/1902_record_section_erasure.md)
restores the rejection of Issue4786c. The [four alternating pairs](section.csv)
repeat the 103-module workload above. The semicolon build is 072f8a16b.
The fixed build includes 7487426f1 and the record section correction.
All outputs match. Mean wall time moved from 3.60 to 3.67 s with two
slower pairs. Instructions ranged from 31.77 to 31.94 billion across
the builds. The instance change and shared host prevent assigning the
timing difference to the section correction alone.
