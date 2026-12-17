# Split the preceding input after a higher constructor refinement

Cubical's univariate list addition first matches the right input with
the empty polynomial. The next cases need to refine the left input
under a point or a line on the right. The previous splitter admitted
the latest input and fields of its refinement but missed the other
exposed argument.

Allow exactly the preceding exposed slot when the latest has a point
or line refinement. Keep the existing relevance, datatype and boundary
checks, including the limit of two interval coordinates. Leave the
direct replacement shortcut restricted to the newest slot. The earlier
split must substitute each endpoint through the later refinement.

Pinned Agda 2.8.0 and all four evaluator modes agree on a reduced
binary projection and seven negative controls. The positive takes 251
steps, with a resource failure at 250. Keep both endpoint failures,
a wrong square and the missing square in the indices suite. All 3,166
release cases in core, elab and upstream accepted/rejected fixtures
passed, along with formatting, lint and the line limit.

At f92da774 UnivariateList.Properties advances from the unsupported
split at line 79 to a termination diagnostic at line 77. It remains
outside the checked set. See [measurements](../bench/history/2026_12_17_preceding_split/README.md).
