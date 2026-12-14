# Anonymous binders in syntax declarations

Agda 2.8.0 accepts `syntax select b (λ _ → x) (λ _ → y) = when b then x
else y`, a notation whose arguments each bind a variable that the notation
does not mention. A module that imports `select` can use the notation too.
Ag2O rejected the declaration with "this name is used for two holes",
because it treated both `_` binders as the same named hole. Agda still
rejects two binders with the same name (`λ z → x` and `λ z → y`):
"syntax must use unique argument names".

## Decision

`Notations.declare` leaves a binder written `_` out of the holes. It is
neither checked for uniqueness nor required in the notation. The plan
records it with `Session.anonymous_binder`, a negative index, in place of a
hole position. The plan keeps no token of the declaring module, so an
importing module reads it unchanged. At a use, `Expression` gives such a
binder an `_` atom at the notation's first token, and
`check_written_argument` binds it as `_`: the argument becomes `λ _ → x`.

## Evidence

The pinned Agda accepts the declaration and a use in an importing module.
It rejects the repeated named binder. `notations_test.ml` checks both, and
`notations.agda` keeps the accepted form.
