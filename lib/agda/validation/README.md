# Validation

`ag2o-validation` is applicative validation, after the Haskell `validation`
package: independent checks report all of their errors at once, and
dependent checks short-circuit.
[Decision 1332](../../../.x/decisions/1332_typed_declarative_ui.md)
describes how it fits the UI libraries.

| Module | Contents |
| --- | --- |
| `validation.core` | `Validation`, `_⊛_`, `_>>=_`, and their laws |

## Theorems

| Name | Statement |
| --- | --- |
| `errors-⊛` | Combining two checks keeps the errors of both, in order |
| `⊛-success` | A combination succeeds only when both sides succeed |
| `map-id`, `map-∘` | The functor laws |
| `identity`, `homomorphism`, `interchange`, `composition` | The applicative laws |
| `not-from-bind` | Accumulation is not the application that the short-circuiting `_>>=_` induces |
