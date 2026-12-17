# Path fields with named implicit parameters

Compare 82e7e64ed (named23a) and its [branch rule](../../../decisions/2394_named_branch_centres.md)
change (branch23c) on Cubical f92da774 with the pinned release compiler.
The [samples](runs.tsv) on an Apple M5 Pro repeat the [nested pair
controls](../2026_12_17_nested_pair_branches/README.md) in ABBA order.
Successful output matched byte for byte. Run from the Cubical root.

    /usr/bin/time -lp ag2o check --jobs 1 --include . --diagnostics compact Cubical/PATH.agda

Mean retired instructions changed by +0.29% on Foundations.Univalence
and −0.09% on ZCohomology.Base. Mean peak RSS changed by −0.18% and
+0.16%. Mean user time was unchanged and +0.54%, respectively. The
first candidate Univalence run took 2.44 s vs 0.15–0.21 s for the
others on the busy host. Mean ZCohomology.Base wall time fell 1.93%.

The new positive test as Demo.agda with the unused eliminator below
between P and law passed with 1,081 steps and exhausted 1,080 in each
mode. Use --max-steps and --eval-mode to check these boundaries.

    elim : (B : ⊤ → Set) → B tt → (x : ⊤) → B x
    elim B b tt = b
