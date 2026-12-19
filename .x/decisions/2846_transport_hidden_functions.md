# Infer transported functions before introducing hidden inputs

Equality's Functor transports the morphism map with two implicit
inputs. Checking the application under two new lambdas first made
its family depend on those inputs. Conversion with the expected
transport then failed.

For a named application with a family hole, an argument and a
hidden lambda in an implicit function position, infer the application
as a whole and unify its type with the entire expected function type.
Handle both an operand of a syntax declaration and a parenthesized
application. Continue checking the dependent placeholder.

Agda 2.8.0 with double checking and the checker agree on both forms,
a different map and an omitted proof. Functor advances from line
270 to an unresolved implicit argument at line 556. No coverage is
recorded. Concurrent controls show a lower mean on Substitution
and a higher mean on Function-universe with slightly higher peak
resident sizes on both.

See the [control measurements](../bench/history/2026_12_20_transport_hidden_functions/README.md).
