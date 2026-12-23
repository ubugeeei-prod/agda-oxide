module Inline = Definition_inline

(* Bind [count] more arguments around a case tree. *)
let rec wrap count tree =
  if count = 0 then tree else wrap (count - 1) (Term.Bind tree)

let refuse e =
  Session.unsupported e
    (Term.origin e.Session.core)
    "copattern translation of an inline non-eta record constructor"

(* The record of an inline constructor application, and its fields. Each new
   projection must be safe outside the termination group of [id]. *)
let constructed_fields e id body =
  let rec collect fields = function
    | Term.App (fn, field) when Inline.field e id field ->
        Term.tick e.Session.core;
        collect (field :: fields) fn
    | Term.Con con
      when fields <> []
           && Interface.constructor_mode e.session.view con
              = Interface.Inline_non_eta ->
        ((Session.constructor_of e con).Term.datatype, Array.of_list fields)
    | _ -> refuse e
  in
  collect [] body

(* The record type that the result of the owner is, with its parameters. *)
let result_record e (ctx : Session.ctx) result ~record ~arity ~fields =
  match result with
  | Term.VDef (data, spine) when data = record && ctx.level = arity -> (
      match Session.datatype_of e data with
      | Some info when Array.length info.Term.projections = fields ->
          let arguments = Session.arguments_of_spine e spine in
          (info, Context.take info.parameters arguments)
      | _ -> refuse e)
  | _ -> refuse e

(* Agda's recordRHSToCopatterns changes definitional equality for non-eta
   constructors. Keep the checked fields behind projections. Open the
   result while enclosing copatterns are still installed: an earlier
   field may need to reduce to reveal this record. *)
let inline_record e id tree =
  let core = e.Session.core in
  let arity, body =
    match Termination.inline_body 0 tree with
    | Some inlined -> inlined
    | None -> refuse e
  in
  let record, values = constructed_fields e id body in
  let owner = Term.global core id in
  let ctx, result =
    Copatterns.open_result e (Context.empty ()) owner.type_value
  in
  let info, parameters =
    result_record e ctx result ~record ~arity ~fields:(Array.length values)
  in
  Session.warn e (Term.origin core) InlineNoExactSplit
    "Exact splitting is enabled, but the clause is no longer a definitional \
     equality because it was translated to a copattern match";
  let self = Eval.eval core ctx.env body in
  let field index =
    Term.charge core (arity + info.parameters + 1);
    if Term.irrelevant_field info index then Term.erased
    else
      let projection = Term.global core info.projections.(index) in
      let type_ =
        List.fold_left (Session.instantiate_pi e) projection.type_value
          (parameters @ [ self ])
      in
      e.auxiliaries <- e.auxiliaries + 1;
      let name =
        Printf.sprintf "%s-inline-%d" (Term.short_name owner.name) e.auxiliaries
      in
      let aux =
        Session.add_function e ctx name (Eval.quote_signature core arity type_)
      in
      Session.install e aux (wrap arity (Term.Body values.(index)));
      aux
  in
  let fields = Iarray.init (Array.length values) field in
  wrap arity (Term.Copattern { record; fields })

(* Eta expansion may solve a goal with a constructor abstracted over
   its context. A fixed unmarked head stays unmarked under substitution.
   Stop at variables and projections, and leave marked wrappers to the
   conservative refusal since their fields could need translation. *)
let is_unmarked e con =
  Interface.constructor_mode e.Session.session.view con = Interface.Not_inline

(* A macro can solve one goal by applying another solved goal to
   the local parameters. Instantiation follows those substitutions,
   but does not unfold a named function to look for a constructor. *)
let rec has_unmarked_head e aliases term =
  let core = e.Session.core in
  Term.tick core;
  match term with
  | Term.App (fn, _) | Term.Lam (_, fn) -> has_unmarked_head e aliases fn
  | Term.Con con -> is_unmarked e con
  | Term.Def id -> id >= 0 && Option.is_none (Session.projection_site e id)
  | Term.Meta id when aliases > 0 -> (
      match core.Term.metas.(id).Term.solution with
      | Some (Term.VLam (_, closure)) ->
          has_unmarked_head e (aliases - 1) closure.body
      | _ -> false)
  | _ -> false

(* Whether a solution cannot be a marked constructor. Sorts and datatype heads
   cannot reduce to constructors. *)
let is_ordinary e = function
  | Term.VCon (con, _) when is_unmarked e con -> true
  | solution
    when Inline.unmarked_lambda e.Session.core (has_unmarked_head e 32) solution
         || Inline.ordinary_result e solution ->
      true
  | Term.VSort _ | Term.VPi _ | Term.VLit _ -> true
  | Term.VDef (data, _) -> Option.is_some (Session.datatype_of e data)
  | _ -> false

(* How the constructor at the head of a term is marked. *)
let rec head_mode e term =
  let core = e.Session.core in
  Term.tick core;
  match term with
  | Term.App (fn, _) | Term.Lam (_, fn) -> head_mode e fn
  | Term.Con id -> Interface.constructor_mode e.session.view id
  | Term.Meta id -> (
      match core.Term.metas.(id).Term.solution with
      (* Agda instantiates the clause before translating constructor
         heads. An open goal has no constructor at this point. A later
         use of a local definition can solve it, and ordinary goal
         checking still rejects an unresolved hole. *)
      | None -> Interface.Not_inline
      | Some solution when is_ordinary e solution -> Interface.Not_inline
      | Some _ -> refuse e)
  | _ -> Interface.Not_inline

(* Whether a constructor of a record without eta builds the term, or a field
   of it. Expanding an eta constructor may expose a marked non-eta field. *)
let rec builds_inline_record e term =
  match head_mode e term with
  | Interface.Inline_non_eta -> true
  | Interface.Not_inline -> false
  | Interface.Inline_eta -> fields_build_record e term

and fields_build_record e term =
  Term.tick e.Session.core;
  match term with
  | Term.App (fn, argument) ->
      builds_inline_record e argument || fields_build_record e fn
  | Term.Lam (_, body) -> fields_build_record e body
  | _ -> false

let rec needs_translation e tree =
  Term.tick e.Session.core;
  let branch_needs (_, branch) = needs_translation e branch in
  match tree with
  | Term.Body term -> builds_inline_record e term
  | Term.Bind rest | Term.Bound (_, rest) -> needs_translation e rest
  | Term.Split { branches; _ } ->
      Iarray.exists (Option.fold ~none:false ~some:branch_needs) branches
  | Term.Split_literal { cases; fallback; _ } ->
      Iarray.exists branch_needs cases || needs_translation e fallback
  | Term.Copattern _ | Term.Unreachable -> false

let translate_inline_constructors e id tree =
  if needs_translation e tree then inline_record e id tree else tree
