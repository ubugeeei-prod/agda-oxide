# Check public import selections under fatal warnings

## Decision

Identify the exact public keyword of a direct top-level open and the
source names of ordinary renamings with an explicit selection. Restrict
the latter to directives without hiding or module items. The scope
checker already checks the selected and renamed targets together, rejects
collisions, and reports missing exports and repeated selections. An empty
list following a directive keyword cannot be an absurd pattern.

Keep a temporary byte per token only on the fatal-warning path. This
ties the exemption to the parsed occurrence, including across comments,
and leaves an unrelated directive in the same file subject to refusal.

## Evidence

Agda 2.8.0 accepted the selected and empty-list re-exports. Both checkers
reject unselected collisions, a repeated target, a missing name, duplicate
selection and a public import without opening. Unselected collisions
and useless public imports still receive a conservative refusal.
The checker and warning-trigger suites passed. All four evaluators
checked the public String, Char and Word base modules of Cubical Mini and
the List, Bool and Int type modules of Kitcat with their library flags.
Each file only assembles exports and contributes zero new definitions.

## Open questions

How should a renamed module interact with its implicitly selected
namespace? Keep the existing refusal until this case has a complete
collision check. Imported usage warnings also need separate treatment.
