(* What a slot stands for and what depends on it. *)

let relevant_slot (ctx : Session.ctx) slot =
  let binder = Context.slot_binder ctx slot in
  not (binder.Term.erased || binder.irrelevant)

(* Substitution must leave a telescope that can be put in dependency
   order. For example, solving [A := F x] is circular when [x : A].
   Follow the current types, since earlier refinements may already
   have changed dependencies. Queue each level at most once. *)
let depends_through_types ?(before_field = 0) ?(before_tail = 0) e
    (ctx : Session.ctx) slot term =
  match term with
  | Term.Con _ | Term.Def _ | Term.Lit _ | Term.Meta _ -> false
  | _ ->
      let seen = Array.make ctx.level false in
      let pending = Stack.create () in
      let enqueue level =
        if not seen.(level) then (
          seen.(level) <- true;
          Stack.push level pending)
      in
      let visit term =
        Context.iter_free_levels ~record_slot:slot ~before_field ~before_tail
          ctx.level enqueue term
      in
      visit term;
      let types = Array.of_list ctx.types in
      while (not seen.(slot)) && not (Stack.is_empty pending) do
        Term.tick e.Session.core;
        let level = Stack.pop pending in
        visit
          (Index_parameters.dependency_type e ctx.level slot
             types.(ctx.level - 1 - level))
      done;
      seen.(slot)
