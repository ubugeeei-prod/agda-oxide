# Recognize the remaining domain after an early split in a rewrite

The case tree for `repeat f zero x = x` splits on the count before
binding the last argument. A leading run of binders alone therefore misses
the remaining domain. Also inspect the declared Pi telescope for an
unconsumed relevant, non-erased binder. Compare arguments of matching
heads using conversion on the same fresh variable as before. An available
domain alone never establishes equality.

Both checkers accept rewriting at zero and reject the successor case.
The pinned STLCSubst.Soundness and STLCSubst.README now check in all
four modes. CPU time rose in this concurrent control while average
instruction counts differed by less than 0.1%.

See the [control measurements](../bench/history/2026_12_18_partial_split_rewrite/README.md).
