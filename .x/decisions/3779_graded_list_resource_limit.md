# Locate the resource limit in the list recursor equality

[Agda accepted](3735_graded_type_theory_timeouts.md) the pinned
Graded Type Theory list rules. Earlier Ag2O attempts stopped at
external memory guards. Replay the root in a fresh release process
at `78fd422b9`, keeping the checker limits and both manifest roots.
The external observer would stop the process above 4,170,000 KiB
resident. It did not intervene.

```sh
dir=.x/fixtures/git/graded_type_theory
rtk proxy env OCAMLRUNPARAM=b,o=12 /usr/bin/time -lp ag2o check \
  --jobs 1 --eval-mode reference --diagnostics compact \
  --include "$dir" --include .x/fixtures/git/standard_library/src \
  "$dir/Definition/Typed/Consequences/Admissible/List.agda"
```

The working trees matched Graded Type Theory at
`fbe73619ae020bee2ca5caabf97903d1eef5df7d` and the standard library at
`2a5a0dec0a3cb5c87468ce101388a513d39dbf10`. The process used 293.34
seconds of user CPU and 4.93 seconds of system CPU over 552.40
seconds elapsed. Peak RSS was 3,857,612,800 bytes. Other checks
ran concurrently.

Ag2O exited with status 3 at 504:7, the `PE.refl` argument to
`check-and-equal-type-and-terms-sound` in `⊢listrec-cons≡`. Keep
this root and its importer `Everything` open. The compact resource
diagnostic does not identify which limit fired. How much work
does the checker repeat when reducing the encoded substitutions
in this equality?
