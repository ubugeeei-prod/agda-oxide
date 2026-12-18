# Retry nested record splits in erased helpers

In Cubical Mini's Foundations.Erased the local proof go at line 94
splits a dependent pair before the enclosing expression supplies
its second field's type. The [local retry](1327_stuck_where_helpers.md)
was unavailable in compile-time mode.

Allow the existing pending nested record split for an erased owner.
Keep the compile-time exclusion on the other pending telescope cases.
On retry, restore the owner's erased position for the duration of
the definition check. The enclosing expression stays in its own mode.
A final retry must still check the split and its body.

Agda 2.8.0 and the release checker accept the erased helper and
reject a runtime reference to it, a runtime use of its erased field,
a wrong result and a helper whose use never fixes the field family.
The original file reaches an untyped module parameter at 102:79.

[Replay and controls](../bench/history/2026_12_19_erased_record_split/README.md)
