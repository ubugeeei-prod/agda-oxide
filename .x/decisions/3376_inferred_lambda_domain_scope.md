# Keep erased parameters in inferred lambda domains

The domain inferred for an unannotated lambda belongs to its type.
In a local definition such as `λ (@0 h) → Erased (∀ x → f (h x) ≡ x)`
the domain can be a function between two erased type parameters.
Creating it as an untyped runtime hole removed both parameters before
the body or the application could determine the type.

Use the full context for this domain, retaining its ordinary scope
and occurs checks. Keep the binder quantity and body checking mode
unchanged. Runtime holes continue to use the restricted context.

Agda 2.8 and the changed checker accept the reduced example, reject
the runtime use of the erased function and reject a missing endpoint.
The previous checker left the lambda domain unsolved. In Equality,
`Erased/Level-1` advances from 1908:17 to a blocked function application
at 2138:48. This path remains uncounted.

See the [control measurements](../bench/history/2026_12_21_inferred_lambda_domain_scope/README.md).
