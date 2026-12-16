# Generalized levels in Cubical Mini

[Decision 2200](../../../decisions/2200_signature_levels.md)

Fresh reference processes on the same M2 Max with OxCaml 5.4.0+ox,
one job and default limits. Use the [Mini procedure](../2026_12_16_mini_foundations/README.md#verification)
with ABBA order. The first comparison isolates the source change in
751e68d3 from ad3f9a59. The second isolates 1de0c5c7 from 374fbc0f.
The results matched at 66, 56 and 16 definitions respectively for
Isomorphism, Equiv.Base and Transport.

| Change | Module | Wall s A / B | Peak RSS bytes A / B | Retired instructions A / B |
| --- | --- | --- | --- | --- |
| Action | Isomorphism | 1.27, 0.97 / 1.77, 1.06 | 62324736, 62373888 / 62439424, 62308352 | 5293654275, 5294099823 / 5291544982, 5294994667 |
| Action | Equiv.Base | 0.43, 0.31 / 0.37, 0.37 | 37126144, 37027840 / 37011456, 37044224 | 2061973966, 2057857822 / 2059807633, 2069876972 |
| Retry | Isomorphism | 0.53, 0.51 / 0.53, 0.52 | 62259200, 62210048 / 62013440, 62062592 | 5286807213, 5280230818 / 5276934954, 5284738844 |
| Retry | Transport | 0.22, 0.22 / 0.22, 0.22 | 37699584, 37683200 / 37584896, 37535744 | 2122316769, 2123350493 / 2131168173, 2128480199 |

The first comparison overlapped full verification. Wall time varied
substantially. Transport instructions increased slightly after retry.

## Controls

The action examples with a non-eta class agree with Agda 2.8.0
double checking in all four modes on two accepts and four rejections.
With eta, Agda accepts two extensionally identical instances where
Ag2O still refuses to pick a binder.

The retry examples in generalized_constraints_test.ml check a
transport proof with an inferred level. Agda double checking and all
four modes agree on the proof and its explicit-lambda form and reject
a wrong endpoint and an unresolved hole. With a second instance
supplying reflexivity for the result record, ordinary Agda accepts
the implicit right endpoint, as does Ag2O. Agda with `--double-check`
reports UnequalTerms. Giving the endpoint explicitly passes both.
In a separate variant giving just the implicit carrier to the right
projection, Agda reports InstanceNoCandidate and Ag2O accepts on both
versions. The instance selection discrepancy remains open.
