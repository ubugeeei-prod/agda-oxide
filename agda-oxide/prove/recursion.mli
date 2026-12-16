(** The clause around a goal, as a proof search needs it for recursive calls.

    Agda's Mimer proposes a recursive call only with a variable that the
    clause's patterns bind under a constructor, at that argument. This module
    reads those variables from the clause's left-hand side in the source. The
    termination checker still decides every call: the variables only keep the
    search from proposing calls that cannot decrease. *)

type t = {
  defined : string option;
      (** The name the clause defines, when its left-hand side starts with it. *)
  smaller : string list;
      (** Names under a constructor pattern, in source order: the variables
          bound there, and the constructors themselves, which a search does not
          find in its context. A variable bound by a pattern that is only a
          name, or inside a dot pattern, is not smaller. *)
}

val none : t
(** No defined name and no smaller variable. *)

val around : Lex.t -> token:int -> t
(** The innermost clause whose right-hand side, [with] or [rewrite] contains
    [token], looking into modules, blocks, records and [where] declarations. A
    source the parser refuses, or a token outside every clause, is [none]. *)
