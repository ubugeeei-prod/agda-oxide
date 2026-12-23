(* An explicit argument asks whether a stuck family can expose a Pi.
   Clause inversion may let a fresh domain absorb an older unknown.
   Discard every trial assignment, remembering only the constructor
   and whether it needs a fresh predecessor. *)
type choice = Constant of int | Successor of int * int

let choice st first id fields =
  let ctor = Term.constructor_info st id in
  let data = ctor.datatype in
  let info = Term.datatype_info st data in
  if (not info.defined) || info.indices <> 0 || info.record then None
  else
    match fields with
    | [] when ctor.fields = 0 -> Some (Constant id)
    | [ field ]
      when ctor.parameters = 0 && ctor.fields = 1 && info.parameters = 0 -> (
        match
          ( Eval.force st (Eval.force_operand st field),
            Eval.force st (Term.global st id).type_value )
        with
        | Term.VFlex (m, _), Term.VPi (b, Term.VDef (d, []), _)
          when m >= first
               && (not (Term.meta_frozen st m))
               && d = data
               && b.visibility = Term.Explicit
               && (not b.erased) && not b.irrelevant ->
            Some (Successor (id, data))
        | _ -> None)
    | _ -> None

(* The argument of a stuck family that is the metavariable [blocker]. *)
let rec blocking_index core blocker = function
  | Term.EApp argument :: rest -> (
      Term.tick core;
      match Eval.force core (Eval.force_operand core argument) with
      | Term.VFlex (id, _) as index when id = blocker -> Some index
      | _ -> blocking_index core blocker rest)
  | _ -> None

(* Whether the inferred function type has the quantity its sort requires,
   when there is one. [defer] records a check that must wait. *)
let is_permitted e ctx ~defer sort pi =
  let module Erasure = Metas_erasure in
  match sort with
  | None -> true
  | Some sort -> (
      try
        match Erasure.solution_erasure ~index:false e ctx Strong sort pi with
        | Usable -> true
        | Waiting -> defer pi sort
        | Erasure_constraint -> false
      with Erasure.Erased_variable | Erasure.Erased_head -> false)

(* A family stuck on the metavariable [index]. *)
type stuck = {
  e : Session.state;
  ctx : Session.ctx;
  blocker : int;
  family : Term.value;
  index : Term.value;
  expect : int -> Term.value -> Term.value -> unit;
}

(* Solve the index by the chosen constructor. *)
let install { e; ctx; blocker; family; index; expect } sort constructor =
  let core = e.core in
  let first = Term.meta_count core in
  let obligation = ref None in
  (* A second index can still block the quantity check. Only publish
     the pending Pi outside trials, where rollback cannot strand it. *)
  let can_defer = core.solution_trail = None in
  let defer pi sort =
    if can_defer then obligation := Some (pi, sort);
    can_defer
  in
  let result =
    Unify.trial ~commit:true core (fun () ->
        let value =
          match constructor with
          | Constant id -> Term.VCon (id, [])
          | Successor (id, data) ->
              let field = Session.eval e ctx (Session.fresh_meta e ctx) in
              obligation := Some (field, Term.VDef (data, []));
              Term.VCon (id, [ { Term.operand_raw = field } ])
        in
        Unify.equate core ctx.level index value;
        match Eval.force core family with
        | Term.VPi _ as pi when is_permitted e ctx ~defer sort pi -> ()
        | _ -> raise Term.Mismatch)
  in
  let publish (meta, type_) =
    (* Only a successor choice created a new field. The other
       obligation checks the replayed Pi at its original sort. *)
    (match constructor with
    | Successor _ -> Term.adopt_metas core ~first blocker
    | Constant _ -> ());
    expect (Term.meta_origin core blocker) meta type_
  in
  match result with
  | Unify.Fits ->
      Option.iter publish !obligation;
      true
  | _ -> false

(* The constructor that a function type selects through clause inversion.
   Every assignment is discarded. *)
let selected_constructor { e; ctx; family; index; _ } ~fresh =
  let core = e.core in
  let selected = ref None in
  let result =
    Unify.trial ~commit:false core (fun () ->
        let binder = Term.explicit "_" in
        let domain = Session.eval e ctx (fresh ctx) in
        let body = fresh (Session.bind e ctx "" binder domain) in
        let pi = Term.VPi (binder, domain, { Term.env = ctx.env; body }) in
        let first = Term.meta_count core in
        Unify.equate core ctx.level family pi;
        match (Eval.force core index, Eval.force core family) with
        | Term.VCon (id, fields), Term.VPi _ ->
            selected := choice core first id fields
        | _ -> raise Term.Mismatch)
  in
  match result with Unify.Fits -> !selected | _ -> None

let probe ({ e; _ } as stuck) sort =
  let fresh scope =
    match sort with
    | None -> Session.fresh_meta e scope
    | Some _ -> Context.fresh_meta e.core scope
  in
  match selected_constructor stuck ~fresh with
  | Some (Successor _) when e.core.solution_trail <> None || Option.is_some sort
    ->
      (* A later retraction cannot roll back a session obligation. *)
      false
  | Some constructor -> install stuck sort constructor
  | None -> false

let infer ~expect (e : Session.state) ctx blocker family =
  let core = e.core in
  Options.cubical e.options = `None
  && core.operand_capture = None
  && (not (Eval.rewriting_active core))
  &&
  match Eval.force core family with
  | Term.VBlocked (_, spine, _) -> (
      match blocking_index core blocker spine with
      | None -> false
      | Some index -> (
          let stuck = { e; ctx; blocker; family; index; expect } in
          probe stuck None
          (* A function type can mention an erased local inside an erased
             argument. Discard all speculative assignments and check the
             quantity of the actual Pi after replaying a nullary choice. *)
          || e.compile_time = 0 && Options.erasure e.options
             && List.exists (fun (b : Term.binder) -> b.erased) ctx.binders
             &&
             match Session.type_of e ctx family with
             | Some (Term.VSort _ as sort) -> probe stuck (Some sort)
             | _ -> false))
  | _ -> false

let force_operand core operand =
  Eval.force core (Eval.force_operand core operand)

(* Whether two spines are the same variables. *)
let rec same_variables core left right =
  match (left, right) with
  | [], [] -> true
  | Term.EApp x :: xs, Term.EApp y :: ys -> (
      Term.tick core;
      match (force_operand core x, force_operand core y) with
      | Term.VRigid (a, []), Term.VRigid (b, []) ->
          a = b && same_variables core xs ys
      | _ -> false)
  | _ -> false

(* An unsolved second component applied to the spine and the variable bound
   last. *)
let open_component core level meta spine component =
  let is_available meta =
    not (core.Term.metas.(meta).kept || Term.meta_frozen core meta)
  in
  match component with
  | Term.VFlex (inner, Term.EApp last :: rest)
    when inner <> meta && is_available inner
         &&
         match force_operand core last with
         | Term.VRigid (slot, []) ->
             slot = level - 1 && same_variables core spine rest
         | _ -> false ->
      Some inner
  | _ -> None

(* Restrict the component so that the original equation holds, solving
   just the two metavariables. *)
let restrict_component (e : Session.state) level meta spine value inner =
  let core = e.core in
  let projection = Session.Ids.find_opt e.session.fields in
  let solved = core.solved and count = core.meta_count in
  Unify.trial ~commit:true core (fun () ->
      if
        not
          (Unify.restrict_datatype_arguments ~projection ~projected:true core
             level meta spine value
          && Term.meta_solved core inner)
      then raise Term.Mismatch;
      let left = Term.VFlex (meta, spine) in
      Unify.equate core level left value;
      if
        core.solved <> solved + 2
        || core.meta_count <> count + 1
        || not
             (Term.meta_solved core meta
             && Unify.convertible core level left value)
      then raise Term.Mismatch)
  = Unify.Fits

let specialize_pair (e : Session.state) level meta spine value pair =
  let core = e.core in
  match force_operand core pair with
  | Term.VCon (_, [ second; _ ])
    when not (core.metas.(meta).kept || Term.meta_frozen core meta) -> (
      match
        open_component core level meta spine (force_operand core second)
      with
      | Some inner -> restrict_component e level meta spine value inner
      | None -> false)
  | _ -> false

let specialize_equation (e : Session.state) (equation : Term.postponed) =
  let core = e.core in
  Term.tick core;
  (not equation.guarded)
  &&
  match (Eval.force core equation.left, Eval.force core equation.right) with
  | ( Term.VFlex (meta, spine),
      (Term.VRigid (_, [ Term.EApp pair; Term.EApp _; Term.EProj _ ]) as value)
    )
  | ( (Term.VRigid (_, [ Term.EApp pair; Term.EApp _; Term.EProj _ ]) as value),
      Term.VFlex (meta, spine) ) ->
      specialize_pair e equation.level meta spine value pair
  | _ -> false

(* A local equality between two applications can specialize a hidden
   pair at the endpoints before its common result type has been fixed.
   In [?B Γ = r.field u (X , ?s Γ y)] inspect the original equation
   while [y] is still a variable. Only keep a single scope restriction
   that lets ordinary assignment and conversion solve that equation. *)
let projected_pair (e : Session.state) =
  let core = e.core in
  let rec scan limit = function
    | equation :: rest when limit > 0 ->
        specialize_equation e equation || scan (limit - 1) rest
    | _ -> false
  in
  Options.cubical e.options = `None
  && core.operand_capture = None
  && core.solution_trail = None
  && (not (Eval.rewriting_active core))
  && scan 32 (Term.postponed core)
