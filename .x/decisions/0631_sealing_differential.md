# Sealing differential

The proof lane compares generated programs with pinned Agda 2.8.0. This
record covers `opaque`, `unfolding`, and `abstract`. A sealing leak is a
wrong acceptance: an equation that holds only by a sealed body would be
accepted where Agda keeps the body hidden.

## What is tested

The "sealing differential" case in
[`declarations_test.ml`](../../agda-oxide/semantics/elab/declarations/declarations_test.ml)
generates 3,000 modules from seed 1, each with one to three uses from
eighteen templates. One time in four, the template has one mistake:

- an equation about an opaque or abstract value, an opaque type
  inhabited by a numeral, a constructor of an abstract datatype, a
  function that splits on one, and eta for an abstract unit record. Each
  is right inside its block. The mistake places it after the block;
- an opaque block that unfolds an earlier one, and a chain of three
  where the last unfolds the second and so, transitively, the first. The
  mistake leaves out the `unfolding` clause or states a wrong value;
- an `unfolding` clause naming `N.s` of a module application `N = M n`,
  or `A.x` of a submodule. The mistake leaves it out or states a wrong
  value;
- an `unfolding` clause naming an opaque definition. The mistake names a
  transparent alias of it, which unfolds nothing;
- an opaque lemma `x ≡ n` used outside the block. The mistake states it
  at `n + 1`;
- a transparent `e = suc a` over an abstract `a`, equal to `suc a` but,
  by mistake, stated equal to `suc n`;
- an opaque function applied to `2`, and two opaque values with equal
  bodies. The mistakes equate the application with its value and the two
  values with each other;
- an abstract value of a submodule used in a later abstract block of the
  parent, or in one of the submodule, and an abstract value of the
  parent used in an abstract block of a later submodule. The mistakes
  state a wrong value.

Pinned Agda 2.8.0 accepts 1,632 cases and rejects 1,368 with
`UnequalTerms`, `AbstractConstructorNotInScope`, and `SplitOnAbstract`.
agx agrees on every case. In both, an abstract definition is unfolded in
abstract blocks of its own module and its submodules, but not of its
parent. A draft template compared `λ u → u` with `λ _ → record {}` at an
abstract record; Agda rejects `record {}` there with `ShouldBeRecordType`
even inside the block, and agx agreed, so the template states eta for
two variables instead.

The test pins the verdicts and the digest of the sources.
`AGX_SEALING_DUMP`, `AGX_SEALING_SEED`, and `AGX_SEALING_COUNT` write the
cases of another seed to a directory with agx's verdicts.

This is executable conformance evidence on generated inputs. It does not
cover sealed definitions across imported modules, `abstract` together
with `opaque`, instances or rewrite rules over sealed names, or `with`
on a sealed value.
