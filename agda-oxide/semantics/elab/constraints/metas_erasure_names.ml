(* Like Agda's [usableMod], judge a call in a solution by its name: the body of
   a run-time definition passed its own check. When no erased name or variable
   occurs anywhere, every position is usable. *)

exception Undecided

let all_runtime (e : Session.state) ctx solution =
  let require usable = if not usable then raise_notrace Undecided in
  let definition id =
    require
      (id = Term.erased
      || (id >= 0 && not (Session.Ids.mem e.session.erased id)));
    false
  in
  let variable level =
    require
      (level < ctx.Context.level
      && not (level >= 0 && (Context.slot_binder ctx level).Term.erased))
  in
  let open_meta id = require (Term.meta_frozen e.core id) in
  (* The domain of an erased input may be erased, but it is read as well. That
     can only leave more to the full check. *)
  let lambda binder = require (not binder.Term.erased) in
  match
    Value_graph.iter e.core { definition; variable; open_meta; lambda } solution
  with
  | () -> true
  | exception (Undecided | Value_graph.Unread) -> false
