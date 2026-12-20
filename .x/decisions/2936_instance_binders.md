# 2936. Recover the hidden binders of solved instance families

An omitted binder tactic can explicitly wait for instance resolution.
While reflecting that verified witness, recover the visibility of each
lambda from the instantiated parameter type. A generated solution
for a hidden family had exposed a visible binder. A tactic testing
visibility then accepted the wrong branch and rejected the right one.
When replaying a reflected application at a polymorphic target,
preserve its trailing binders and unify with the expected type.

Readback can merge a natural literal and a chain of constructors.
Keep the entire reflected literal opaque when that happens in a
witness. The computation can unquote the closed number at its checked
type. It cannot inspect an invented spelling. Keep ordinary quoteTerm
restrictions from decision 0567.

Positive and negative reduced tests agree with Agda, including the
visibility test and a wrong numeral. Lint and 1,449 focused tests
passed. Can a larger witness retain an opaque function body while
exposing only the checked binder? See the
[measurements](../bench/history/2026_12_21_instance_binders/README.md).
