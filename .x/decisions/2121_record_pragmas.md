# Decide display and inline targets using record identities

## Decision

For a local projection with the receiver omitted by a wildcard, check
that the unqualified right side resolves to a distinct copy of that
projection. Resolve the mixfix expression and require all ordinary
variables exactly once in the order bound. Limit this recognition to
eight names and seventeen right-side tokens. Other forms retain the
conservative refusal when a warning is fatal. An ordinary open names
the original projection, so displaying it through itself would recurse.

Resolve a record's constructor keyword in the module namespace. Follow
Agda 2.8.0's copattern eligibility check. Keep the existing refusal for
coinductive constructors. Carry constructor inlining across session
forks and remove the mark on NOINLINE. Check clause trees only when
there are marks. Refuse non-eta constructor results, even inside marked
eta wrappers, and unresolved heads that could become such results.

## Rationale and evidence

The upstream rules for [display forms](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Rules/Display.hs)
and [constructor inlining](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/RecordPatterns.hs)
require resolved identities. Exact splitting can change when a non-eta
constructor is returned. Writing an INLINE pragma alone does not make
the split inexact.

[Checks and controls](../bench/history/2026_12_16_record_pragmas/README.md)
include recursive display, discarded variables, unresolved names and a
nested constructor where Agda emits InlineNoExactSplit.

## Open questions

When can constructor returns be translated to copatterns with equivalent
termination and reduction? Until that translation is available, the
checker can reject cases accepted by Agda, including a return with
a meta at the head. Display rendering remains outside this check.
