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
  let install arg constructor =
    let first = Term.meta_count st in
    let obligation = ref None in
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
          | Term.VPi _ -> ()
          | _ -> raise Term.Mismatch)
    in
    match result with
    | Unify.Fits ->
        Option.iter
          (fun (meta, type_) ->
            (* The declaration owning the index also owns its field.
               Publish its type only after replay has exposed a Pi. *)
            Term.adopt_metas st ~first blocker;
            expect (Term.meta_origin st blocker) meta type_)
          !obligation;
        true
    | _ -> false
  in
  let probe arg =
    let tag = ref None in
    let result =
      Unify.trial ~commit:false st (fun () ->
          let binder = Term.explicit "_" in
          let domain = Session.eval e ctx (Session.fresh_meta e ctx) in
          let body =
            Session.fresh_meta e (Session.bind e ctx "" binder domain)
          in
          let pi = Term.VPi (binder, domain, { Term.env = ctx.env; body }) in
          let first = Term.meta_count st in
          Unify.equate st ctx.level family pi;
          match (Eval.force st arg, Eval.force st family) with
          | Term.VCon (id, fields), Term.VPi _ ->
              tag := choice st first id fields
          | _ -> raise Term.Mismatch)
    in
    match (result, !tag) with
    | Unify.Fits, Some (Successor _) when st.solution_trail <> None ->
        (* A later retraction cannot roll back a session obligation. *)
        false
    | Unify.Fits, Some constructor -> install arg constructor
    | _ -> false
  in
  Options.cubical e.options = `None
  && st.operand_capture = None
  && (not (Eval.rewriting_active st))
  &&
  match Eval.force st family with
  | Term.VBlocked (_, spine, _) -> (
      match index spine with Some arg -> probe arg | None -> false)
  | _ -> false
