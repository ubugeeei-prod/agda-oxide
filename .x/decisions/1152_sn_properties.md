# Infer an indexed motive before checking path operands

At `Cubical/HITs/Sn/Properties.agda` line 451, the second branch
of the wedge eliminator ends in a choice between constructors
named `base`. Two pieces of type information were missing.

* In a Cubical application returning a function, check a leading
  explicit underscore when the next binder or the one after another
  explicit binder is an implicit function parameter. Keep planning the
  rest of the application so its expected result can constrain the
  motive before checking the lambdas. This reuses the existing typed
  argument and result comparison. The lookahead examines at most two
  more binders.
* The truncation map at zero returns a unit record with eta. The
  successor case produces a constructor of an ordinary datatype.
  Comparing the former by fields does not identify its constructor.
  But a saturated constructor of a different, non-record datatype
  cannot be the unit result. In that case allow the existing unique
  clause inversion to run. Require an unsealed call at the exact
  arity of every clause, with fixed constructor results whose owners
  are defined and unsealed. Exclude rewriting and operand capture.
  An unknown head, a head obtained from a supplied argument or a
  second match cannot select a clause. The chosen patterns must still
  unify and the unfolded result must compare with the original target.

The [wedge regression](../../agda-oxide/semantics/elab/expressions/heads_test.ml)
needs both changes. Wrong indices, a constructor of a different
sphere and an unresolved truncation level all fail. A predecessor
not fixed by the result must stay unknown. Abstract calls must stay
opaque even when the body would produce the requested constructor.

See the [replay and measurements](../bench/history/2026_12_14_sn_properties/README.md).
Can written numeric indices also retain the motive without changing
the treatment of overloaded numerals?
