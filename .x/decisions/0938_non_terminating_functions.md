# Keep standalone NON_TERMINATING functions out of conversion

[Agda 2.8.0](https://agda.readthedocs.io/en/v2.8.0/language/termination-checking.html#pragmas-and-options)
retains a marked function for execution but leaves applications stuck during
checking. The standard library uses this distinction in `IO.Base.run`.
The [earlier refusal](0619_rewriting_differential.md) remains for forms
outside the following rule. `TERMINATING` remains unsupported.

Recognize a pragma immediately before a single signature and its first
prefix clause, outside any pending group and in a transparent context.
In safe mode let the existing pragma diagnostic reject it. Seal the
signature's global before checking clauses. Ordinary elaboration still
checks every body, coverage and outstanding goals. Installation puts
the case tree directly in the seal. No checking scope can reveal it.
Termination examines the other groups as usual. Refuse a marked group
containing any other definition, including generated helpers, until we
can specify unfolding for the entire group. Code generation retrieves
the retained tree through the existing HIR accessor.

Agda and agx both accepted a marked self-call and reflexivity at identical
stuck applications. Both rejected reduction to the constant body locally,
in an opaque block with explicit unfolding, and after import. Removing
the pragma allowed reduction. Both rejected safe use, a Boolean body
at type Nat, a missing clause, an unsolved hole and a subsequent unmarked
loop. Agda accepts a mutual pair and a local helper that agx still refuses.
The updated `pragmas.agda` model checks the safe-mode and checked-body
conditions. Both tools checked the model. The executable test calls a
marked Boolean function on both inputs. No divergent body was executed.

[Targeted checks and costs](../bench/history/2026_12_13_non_terminating/README.md)
cover all 21 affected roots. General mutual blocks, pragmas at clause
boundaries and interactive top-level normalization remain open.
