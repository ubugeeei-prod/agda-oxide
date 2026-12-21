# 3181. Check constructor queries and branches inside reversible trials

For a normalised constructor inquiry, expose only the shape of its
remaining telescope. For the two-clause pattern lambda, check the
constructor, parameters, telescope, variable order, fully covering
fallback and both result types. Preserve the two fresh obligations
by identity. Discard those specific unsolved goals only when rolling
back the same speculative action. Require all other work to finish.
Withhold any unchecked payload and reject attempts to inspect it,
export a local hole, commit pending work or change its telescope.

Which derived tactics require a checked function body beyond
the shape of its telescope? See the
[measurements](../bench/history/2026_12_21_speculative_constructor_checks/README.md).
