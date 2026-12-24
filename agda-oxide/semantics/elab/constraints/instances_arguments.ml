module Records = Instances_records

(* Defer backtracking on an unknown argument to avoid searching recursively
   for a type that has no known head. A constructor fixes the head even if
   some fields are open. Comparing a candidate may determine those fields,
   including through an instance argument of its own. Levels and frozen
   generalizable variables do not block the search. *)
let non_rigid_argument (e : Session.state) goal =
  let rec within value =
    Term.tick e.core;
    match Eval.force e.core value with
    | Term.VFlex (meta, spine) ->
        (not (Term.meta_frozen e.core meta)) || elims spine
    | Term.VDef (head, spine) ->
        (* Eliminations are stored newest first. A dependent domain can
           only be instantiated with the preceding arguments in order. *)
        let ordered =
          match spine with
          | [] | [ _ ] -> spine
          | _ ->
              List.fold_left
                (fun acc elim ->
                  Term.tick e.core;
                  elim :: acc)
                [] spine
        in
        arguments (Term.global e.core head).Term.type_value ordered
    | Term.VRigid (_, spine) -> elims spine
    | Term.VCon _ -> false
    | _ -> false
  and elims spine =
    List.exists
      (function
        | Term.EApp value ->
            let value = Eval.force_operand e.core value in
            within value
        | Term.EProj _ -> false)
      spine
  and arguments type_ spine =
    match (spine, Eval.force e.core type_) with
    | Term.EApp value :: rest, Term.VPi (_, domain, closure) ->
        let value = Eval.force_operand e.core value in
        let level =
          match Eval.force e.core domain with
          | Term.VDef (id, []) -> id = Term.level_type
          | _ -> false
        in
        ((not level) && within value)
        || arguments (Eval.instantiate e.core closure value) rest
    | _ -> elims spine
  in
  within goal

(* An instance argument is solved by search, never by eta expansion, so it is
   no obligation of the ordinary kind. *)
let argument_meta e ctx token (binder : Term.binder) domain =
  let ctx = Context.argument_scope binder ctx in
  if binder.visibility = Term.Instance then
    Context.fresh_meta e.Session.core ctx
  else if binder.erased then
    Session.erased_position e true (fun () ->
        Metas.typed_meta e ctx token domain)
  else Metas.typed_meta e ctx token domain

(* Run the tactic of a hidden argument that the candidate's type did not
   determine. *)
let run_tactic e ctx token ((binder : Term.binder), env, action, hole, domain) =
  let core = e.Session.core in
  Metas.refuse_tactic_binder e token binder;
  if Option.is_some core.solution_trail then
    Session.unsupported e token "an instance tactic in a speculative search";
  if core.postponed <> [] then Metas.retry_equations e;
  Term.enter core;
  let ctx = Context.argument_scope binder ctx in
  Session.erased_position e binder.erased (fun () ->
      e.hooks.run_tactic ~result:None e ctx token
        (Eval.eval core env action)
        hole domain);
  core.depth <- core.depth - 1

(* Apply the chosen candidate to new arguments. The instance arguments are
   returned for the search. *)
let commit_arguments e ctx token ~bound candidate goal =
  let records = ref [] and tactics = ref [] in
  let fresh = Records.track ~bound records (argument_meta e ctx token) in
  let term, result, instances =
    Instances_candidates.instantiate ~tactics e ctx ~fresh candidate
  in
  let before = e.Session.core.postponed in
  Session.unify e ctx token result goal;
  Records.complete_records e ctx before !records (Session.unify e ctx token);
  (* A parent instance can unblock the carrier read by the chosen tactic. *)
  List.iter (run_tactic e ctx token) (List.rev !tactics);
  (term, instances)
