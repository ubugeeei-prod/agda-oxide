# Compare a sealed path with its eta expansion

[Cubical Mini](https://github.com/cmcmA20/cubical-mini/blob/fba95bc9622375fa5920851f13e7492f1adaf36e/src/Foundations/Base.agda#L520-L527)
uses path composition inside `Jₚ-∙`. Retrying a postponed equation
compares an ordinary application introduced by eta to a path eliminator.
The same sealed composition blocks both terms, which print identically.

For this case require the active path eliminator, a common sealed
function blocker, the newest interval variable on both sides and the
same prefix of arguments. Recover the declared path from the function
type. Compare the entire path boundary including both endpoints, the
family and the level. Use read-only comparison for the prefix and the
boundary. The body stays sealed and new metavariables cannot be solved
by this shortcut.

Other blockers, additional eliminations and unknown boundary data still
take the usual conversion path. The original next needs inference for
path transport. [Checks and costs](../bench/history/2026_12_16_sealed_path_eta/README.md)
