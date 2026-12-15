# Recognize a typed dependent family under fatal warnings

[Cubical Mini](https://github.com/cmcmA20/cubical-mini/blob/fba95bc9622375fa5920851f13e7492f1adaf36e/src/Foundations/Pi/Base.agda#L123)
declares `C : (a : A) → B a → Type ℓ` inside a variable block with
warnings promoted to errors. Generalization creates metavariables for
the dependencies of the written names. Agda 2.8.0's
[computeGeneralization](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Generalize.hs#L333-L351)
warns when an open sort metavariable remains.

Keep the existing source and checked telescope tests together. The
source must bind a single ordinary named argument with a named type,
apply a family to a name and continue to an explicit result. The
elaborated telescope can bind a family of type `A → Set ℓ′` and use a
rigid family applied to the latest bound variable. Both domains have
known sorts. Finish metavariable checking as before.

A bare underscore for the family application or for its result still
takes the undecided warning path. Inferring a binder's type from the
body and recognizing other applied domains remain open.

[Original files, mutations and costs](../bench/history/2026_12_16_dependent_family_sorts/README.md)
