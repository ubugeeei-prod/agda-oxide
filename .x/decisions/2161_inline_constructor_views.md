# 2161. Carry constructor inlining with the defining interface

An earlier import in Cubical Mini's `Foundations/Notation.agda` marked
an inline non-eta constructor in the session. This triggered copattern
translation inside an unrelated import of `Agda.Builtin.Cubical.Equiv`.
The conservative check at line 88 of that builtin could then reject a
module it accepted in isolation. A local NOINLINE on an imported
constructor could also suppress a required `InlineNoExactSplit` in
another module.

Store the eta and non-eta constructor identities in persistent sets on
each module view. Share them on fork. Reuse the imported global ranges
used for inference marks. An annotation in the defining file contributes
an interface event, replayed once through direct and transitive imports.
A local override on an imported constructor changes only the current
view. Preserve the translation checks for all visible marks, including
nested eta wrappers and unsupported metavariable heads. This change
does not alter function inlining or warning policies.

## Evidence

* All 17 small import graphs agreed between ordinary local checks in all
  four evaluator modes and Agda 2.8.0 with `--double-check`. The matrix
  includes both sibling orders, direct and re-exported constructors,
  local INLINE and NOINLINE, and a diamond. It corrects three spurious
  rejections and three missed exact-split rejections.
* Native cache tests exercise both serial and shared caches. Changing the
  provider invalidates a cached import. Failed roots and relay overrides
  do not change the owner's mark. Check, interface, elab and pragma
  suites passed together with lint.
* `interface.agda` proves isolation in a single-constructor event model.
  Pinned Agda with `--double-check` and all four local modes accepted it.
* Ordinary Agda 2.8.0 accepted the unchanged notation module with
  `--no-default-libraries --ignore-interfaces`. Reference, cached, native
  and projection checks accepted the original with one job, default
  limits and the pinned include root.

See [constructor replay samples](../bench/history/2026_12_16_inline_constructor_views/README.md).
