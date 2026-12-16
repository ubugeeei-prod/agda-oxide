(** Where the declaration around a goal ends, so that a fill can be checked
    without the declarations after it.

    Agda checks a module's declarations in order: a declaration's verdict
    depends on the declarations before it and on nothing after it, except
    through constructs that span declarations. The unit around a goal is the
    outermost declaration that contains it, looked for inside module bodies and
    [private], [abstract] and [instance] blocks, together with the clauses and
    pragmas that follow it up to the next other declaration. Mutual blocks,
    records, datatypes and [where] blocks stay whole. A function whose clauses
    continue past the cut, or a forward declaration defined after it, leaves a
    missing definition in the prefix, which the checker refuses.

    Fixity and [syntax] declarations apply to the whole block they are in, also
    to the declarations before them: a document with one after the cut has no
    cut. *)

val cut : Lex.t -> token:int -> int option
(** The byte offset at which the unit around [token] ends: the start of the next
    declaration after it, at the unit's level or an enclosing one. [None] when
    nothing follows the unit, when a fixity or [syntax] declaration follows it,
    or when the source does not parse. *)
