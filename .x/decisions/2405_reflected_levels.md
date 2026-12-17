# Infer the universe of a reflected product

When unifying the quotation of Nat → Nat with a reflected Pi whose
codomain is unknown, the codomain level initially has the bound variable
in its scope. Computing the product sort immediately gave Setω. Scope
alone does not establish dependence.

Use the same level constraint as for a written product in a used sort.
The solver must equate the open level with one outside the binder.
A rigid reference to the binder still forces an infinite universe.
Keep the existing reflected-term diagnostic for invalid function sorts.

Agda 2.8.0 and Ag2O agree on the unknown codomain and on the infinite
sort of (i : Level) → Set i. Both reject that product at Set₁. The
change lets X86.Common reach a nested pattern lambda in derived equality.
This input remains outside the accepted count. See the
[control measurements](../bench/history/2026_12_17_reflected_levels/README.md).
