type solution = {
  token : int;  (** The index of the goal's token in the checked syntax. *)
  replacement : string;  (** Source text that fills the goal. *)
}

type t = {
  checked : Check.t;
  solutions : solution list;  (** In the order the checker reached the goals. *)
  remaining_search : int;  (** Search steps left of [max_search]. *)
}

val run :
  ?max_bytes:int ->
  ?max_steps:int ->
  ?max_search:int ->
  ?max_goals:int ->
  ?path:string ->
  ?load:Check.loader ->
  Source.t ->
  (t, Check.diagnostic) result
(** Bounded function-introduction and assumption search. The elaborator accepts
    a candidate only after its kernel checker confirms the candidate's type, so
    a published solution is part of a completely checked definition. Exceeding
    the search, goal, or rendered-output budget (4096 steps, 64 goals, 1 MiB per
    solution by default) returns a resource diagnostic. Negative limits raise
    [Invalid_argument]. *)

val from_syntax :
  ?library:Check.library ->
  ?max_steps:int ->
  ?max_search:int ->
  ?max_goals:int ->
  ?interact:Elab.interaction ->
  ?path:string ->
  ?load:Check.loader ->
  Parse.t ->
  (t, Check.diagnostic) result
(** Search the goals of already parsed syntax, with the same limits as [run].
    With [interact], an editor check: a goal the search does not solve stays
    open as [Check.from_syntax] describes, so the other goals are still
    searched; such a result is never a check of the source. *)
