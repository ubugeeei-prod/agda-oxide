# Check interval sections on both path faces

The [glued section rule](1078_glued_sections.md) compares the partial
section on its defining faces and the image everywhere. Specialize the
section comparison to the boundary of one path dimension in the
[interval specification](../../agda-oxide/semantics/core/unify/unify.agda).

`IntervalConversion.PathBoundary` substitutes each endpoint for the
chosen atom and runs the existing conversion test twice. In the
four-element De Morgan algebra, exactly the two endpoints satisfy
`i ∨ ~ i = 1`. Substitution preserves evaluation in an environment
where that endpoint already holds. Conversely, fixing a coordinate
produces such an environment. These facts prove soundness and
completeness for interval expressions with all other coordinates free.
General partial elements and refinement of the native checker remain open.

The examples require each endpoint separately and distinguish dimension
zero from dimension one. The term `i ∨ ~ i` agrees with `1` on both
faces while differing at an interior value. Changing `boundary-only` to
claim global equality made Agda 2.8.0 and agx reject its second witness.

Agda 2.8.0 accepted the file with `--safe --without-K --double-check`.
With the change applied to `8c119431`, agx accepted all 138 colocated
specifications under `--safe` with identical output in reference, cached,
native and projection modes. The count for `unify.agda` rose from 988 to
1,015 definitions.
