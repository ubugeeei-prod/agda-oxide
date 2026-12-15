# Refusing an undecided warning never makes a verdict wrong

[Decision 0504](0504_agda_warnings.md) classifies Agda's warnings. agx
decides some: it reports them where Agda does. It leaves others undecided and
refuses a module that makes one fatal where it could arise. Commit `b14dc7be`
moved `PatternShadowsConstructor` from decided to undecided at two kinds of
place: a clause that another clause's split reached, and the variables after
an absurd pattern. This record states, as a model, why that classification
gives no wrong verdict, and which hypotheses it needs.

## The model

[`warning_triggers.agda`](../../agda-oxide/semantics/elab/options/warning_triggers.agda),
module `verdicts`, models a check as a list of sites where Agda may raise a
warning. Each site carries Agda's answer, agx's answer, and a mode:

- `exact`: agx's answer is Agda's, and agx calls `Session.warn`. A fatal
  warning stops the check; another is kept, and a kept error warning rejects
  the module at the end.
- `over`: agx sees the warning wherever Agda raises it, perhaps also
  elsewhere, and calls `Session.undecided`. A fatal warning refuses the
  module; another is ignored. The two places of `b14dc7be` and the trigger
  syntax of `Warning_triggers.refusal` are such sites.
- `strict`: agx's answer is Agda's, and agx rejects where Agda only warns,
  as for a directive that names what a module does not export.

Agda rejects when it raises a warning that is fatal (`--warning=error` and
enabled) or an error warning. `Faithful` states the hypotheses on each site:
at `exact` and `strict` sites agx's answer equals Agda's; at an `over` site
Agda's raising implies agx's seeing, and the warning is not an error warning.

Proved, for every list of faithful sites and every `fatal` and `error`
predicate:

- `accept-sound`: if agx accepts, Agda accepts.
- `reject-sound₀`: if agx rejects, Agda rejects, or agx passed a `strict`
  site where Agda raises a warning that is neither fatal nor an error. That
  second case is the stricter behaviour that decision 0504 records as open.
- `refuse-at`: agx refuses only at an `over` site that it sees and whose
  warning is fatal. A refusal is not a verdict, so it is never a wrong one.
- `kept-rejects`: once an error warning is kept, agx does not accept.

Module `needed` shows, on a one-warning instance, that each hypothesis is
used. Warning at an over-approximated site as if it were exact rejects a
module that Agda accepts (`inexact-warned`, `inexact-agda`), which the first
half of `b14dc7be` fixes. An answer below Agda's, as for variables after an
absurd pattern that agx never binds, accepts a module that Agda rejects
(`unbound`, `unbound-agda`) and is not faithful (`unbound-unfaithful`), which
the second half fixes. Module `needed-benign` shows that an undecided error
warning would be accepted without `--warning=error` while Agda rejects it.

## Conformance

`warning_triggers_test.ml`, case "should leave only benign warnings
undecided", checks the benign hypothesis against the code: every warning that
`Warning_triggers.decided` leaves undecided, over all 157 names, is not one
of `Warnings.error`, and neither is any of the ten names that the checker
passes to `Session.undecided`. That list is written by hand from a search of
the call sites, so a new call site must be added to it.

## What this covers and omits

These are specification proofs about a model, not about `session.ml` or
`clauses.ml`. The model assumes that the module otherwise checks alike in
both, and fixes the warning mode, as options change only in pragmas at the
start. The faithfulness of each site is an assumption: for inexact rows it
rests on the argument of decision 0504 that a split only refines a type, and
for absurd clauses on agx refusing whenever a later pattern binds a
variable. The conformance cases of `b14dc7be` in `check_test.ml` exercise
both places on pinned Agda 2.8.0's answers. Which warnings are shown is not
modelled.
