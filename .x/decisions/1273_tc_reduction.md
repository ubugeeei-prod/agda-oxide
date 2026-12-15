# Read and reapply the default reflected reduction setting

Agda 2.8.0's [TC environment](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Monad/Base.hs#L3497-L3519)
initialises definition reduction with an empty exclusion set. Its
[unquote interpreter](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Unquote.hs#L692-L711)
exposes this setting as a pair and locally replaces it for an action.

Support `askReduceDefs` and `withReduceDefs (false , [])`. The only
reachable policy permits ordinary evaluation. Check the builtin Sigma
constructor, false and the empty list before dispatching the action.
Reusing the continuation keeps operand capture and error handling
intact. No names need traversal or storage. Refuse every restricted
policy before the action runs, including an empty whitelist. Missing
support cannot be converted to a successful alternative by `catchTC`.

Agda 2.8.0 with `--safe --double-check` and the native cases accept
reading and reapplying the default, querying it inside an action and
recovering from a failed assignment. An observer requiring the literal
seven after normalisation fails in Agda under an empty whitelist and
under an exclusion of the definition of seven. Both receive an
unsupported diagnostic here. Agda permits an enclosing handler to
recover from the observer failure. Ag2O still refuses that policy.

The [colocated proof](../../agda-oxide/semantics/elab/reflection/metaprograms.agda)
uses the real reflection primitives to recover the numeral after reading
and reapplying the setting. Agda and all four Ag2O evaluators check it.
Arbitrary reduction policies remain outside this example.

The [measurements](../bench/history/2026_12_14_tc_reduction/README.md)
include the next blocker in standard-library-meta. Nonempty policies
would require controlling conversion and normalisation while still
allowing Agda's unrestricted evaluation of the tactic itself.
