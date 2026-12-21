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

let infer ~expect (e : Session.state) ctx blocker family =
  let st = e.core in
  let rec index = function
    | Term.EApp arg :: rest -> (
        Term.tick st;
        match Eval.force st (Eval.force_operand st arg) with
        | Term.VFlex (id, _) as arg when id = blocker -> Some arg
        | _ -> index rest)
    | _ -> None
  in
  let permitted expected pi defer =
    let module Erasure = Metas_erasure in
    match expected with
    | None -> true
    | Some sort -> (
        try
          match Erasure.solution_erasure ~index:false e ctx Strong sort pi with
          | Usable -> true
          | Waiting -> defer pi sort
          | Erasure_constraint -> false
        with Erasure.Erased_variable | Erasure.Erased_head -> false)
  in
  let install expected arg constructor =
    let first = Term.meta_count st in
    let obligation = ref None in
    (* A second index can still block the quantity check. Only publish
       the pending Pi outside trials, where rollback cannot strand it. *)
    let can_defer = st.solution_trail = None in
    let defer pi sort =
      if can_defer then obligation := Some (pi, sort);
      can_defer
    in
    let result =
      Unify.trial ~commit:true st (fun () ->
          let value =
            match constructor with
            | Constant id -> Term.VCon (id, [])
            | Successor (id, data) ->
                let field = Session.eval e ctx (Session.fresh_meta e ctx) in
                obligation := Some (field, Term.VDef (data, []));
                Term.VCon (id, [ { Term.operand_raw = field } ])
          in
          Unify.equate st ctx.level arg value;
          match Eval.force st family with
          | Term.VPi _ as pi when permitted expected pi defer -> ()
          | _ -> raise Term.Mismatch)
    in
    match result with
    | Unify.Fits ->
        Option.iter
          (fun (meta, type_) ->
            (* Only a successor choice created a new field. The other
               obligation checks the replayed Pi at its original sort. *)
            (match constructor with
            | Successor _ -> Term.adopt_metas st ~first blocker
            | Constant _ -> ());
            expect (Term.meta_origin st blocker) meta type_)
          !obligation;
        true
    | _ -> false
  in
  let probe expected arg =
    let fresh scope =
      match expected with
      | None -> Session.fresh_meta e scope
      | Some _ -> Context.fresh_meta st scope
    in
    let tag = ref None in
    let result =
      Unify.trial ~commit:false st (fun () ->
          let binder = Term.explicit "_" in
          let domain = Session.eval e ctx (fresh ctx) in
          let body = fresh (Session.bind e ctx "" binder domain) in
          let pi = Term.VPi (binder, domain, { Term.env = ctx.env; body }) in
          let first = Term.meta_count st in
          Unify.equate st ctx.level family pi;
          match (Eval.force st arg, Eval.force st family) with
          | Term.VCon (id, fields), Term.VPi _ ->
              tag := choice st first id fields
          | _ -> raise Term.Mismatch)
    in
    match (result, !tag) with
    | Unify.Fits, Some (Successor _)
      when st.solution_trail <> None || Option.is_some expected ->
        (* A later retraction cannot roll back a session obligation. *)
        false
    | Unify.Fits, Some constructor -> install expected arg constructor
    | _ -> false
  in
  Options.cubical e.options = `None
  && st.operand_capture = None
  && (not (Eval.rewriting_active st))
  &&
  match Eval.force st family with
  | Term.VBlocked (_, spine, _) -> (
      match index spine with
      | None -> false
      | Some arg -> (
          probe None arg
          (* A function type can mention an erased local inside an erased
             argument. Discard all speculative assignments and check the
             quantity of the actual Pi after replaying a nullary choice. *)
          || e.compile_time = 0 && Options.erasure e.options
             && List.exists (fun (b : Term.binder) -> b.erased) ctx.binders
             &&
             match Session.type_of e ctx family with
             | Some (Term.VSort _ as sort) -> probe (Some sort) arg
             | _ -> false))
  | _ -> false

(* A local equality between two applications can specialize a hidden
   pair at the endpoints before its common result type has been fixed.
   In [?B Γ = r.field u (X , ?s Γ y)] inspect the original equation
   while [y] is still a variable. Only keep a single scope restriction
   that lets ordinary assignment and conversion solve that equation. *)
let projected_pair (e : Session.state) =
  let st = e.core in
  let projection = Session.Ids.find_opt e.session.fields in
  let force arg = Eval.force st (Eval.force_operand st arg) in
  let available m = not (st.metas.(m).kept || Term.meta_frozen st m) in
  let rec prefix left right =
    match (left, right) with
    | [], [] -> true
    | Term.EApp x :: xs, Term.EApp y :: ys -> (
        Term.tick st;
        match (force x, force y) with
        | Term.VRigid (a, []), Term.VRigid (b, []) -> a = b && prefix xs ys
        | _ -> false)
    | _ -> false
  in
  let candidate level meta spine value pair =
    match force pair with
    | Term.VCon (_, [ second; _ ]) when available meta -> (
        match force second with
        | Term.VFlex (inner, Term.EApp fresh :: rest)
          when inner <> meta && available inner
               &&
               match force fresh with
               | Term.VRigid (y, []) -> y = level - 1 && prefix spine rest
               | _ -> false ->
            let solved = st.solved and count = st.meta_count in
            Unify.trial ~commit:true st (fun () ->
                if
                  not
                    (Unify.restrict_datatype_arguments ~projection
                       ~projected:true st level meta spine value
                    && Term.meta_solved st inner)
                then raise Term.Mismatch;
                let lhs = Term.VFlex (meta, spine) in
                Unify.equate st level lhs value;
                if
                  st.solved <> solved + 2
                  || st.meta_count <> count + 1
                  || not
                       (Term.meta_solved st meta
                       && Unify.convertible st level lhs value)
                then raise Term.Mismatch)
            = Unify.Fits
        | _ -> false)
    | _ -> false
  in
  let rec scan limit = function
    | [] -> false
    | _ when limit = 0 -> false
    | (q : Term.postponed) :: rest ->
        Term.tick st;
        ((not q.guarded)
        &&
        match (Eval.force st q.left, Eval.force st q.right) with
        | ( Term.VFlex (m, args),
            (Term.VRigid (_, [ Term.EApp pair; Term.EApp _; Term.EProj _ ]) as v)
          )
        | ( (Term.VRigid (_, [ Term.EApp pair; Term.EApp _; Term.EProj _ ]) as v),
            Term.VFlex (m, args) ) ->
            candidate q.level m args v pair
        | _ -> false)
        || scan (limit - 1) rest
  in
  Options.cubical e.options = `None
  && st.operand_capture = None && st.solution_trail = None
  && (not (Eval.rewriting_active st))
  && scan 32 (Term.postponed st)
