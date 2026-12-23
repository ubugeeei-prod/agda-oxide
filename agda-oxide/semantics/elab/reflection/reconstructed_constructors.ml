(* Agda's [withReconstructed], for checking a constructor at its type: the
   hidden parameters come back with the syntax of the written datatype. *)

module Values = Reflection_values
module Queries = Reflection_queries
module Declarations = Reflection_declarations

let refuse (r : Tc_run.t) =
  Session.unsupported r.e r.token "reconstructing this constructor"

(* The written arguments of the constructor, which all have to be unknown. A
   speculative constructor check may not introduce field holes. *)
let unknown_arguments (r : Tc_run.t) term =
  let kit = r.kit in
  let nullary name =
    match
      (Term.global r.e.core (Values.name r (Values.operand r name))).definition
    with
    | Term.Constructor info -> info.fields = 0
    | _ -> false
  in
  let unknown argument =
    match Values.view r argument with
    | Term.VCon (tag, [ _; item ]) when tag = kit.arg -> (
        match Values.view r (Values.operand r item) with
        | Term.VCon (id, []) -> id = kit.unknown
        | _ -> false)
    | _ -> false
  in
  match Values.view r term with
  | Term.VCon (tag, [ name; arguments ]) when tag = kit.con ->
      if r.speculating && not (nullary name) then refuse r;
      let supplied = Values.items r (Values.operand r arguments) in
      if not (List.for_all unknown supplied) then refuse r;
      supplied
  | _ -> refuse r

(* An inferred hole can still rule out a nullary constructor inside catchTC.
   Never expose the withheld type or reconstruct from it. *)
let ruled_out_by_hole (r : Tc_run.t) (ctx : Session.ctx) type_ =
  match Values.view r type_ with
  | Term.VDef (id, [ Term.EApp key ])
    when id = Term.erased && r.speculating && r.handled -> (
      match Values.operand r key with
      | Term.VLit (Term.Metavariable key) -> (
          match Hashtbl.find_opt r.stand_ins key with
          | Some (_, _, level, Tc_run.Inferred_hole) -> level = ctx.level
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Ordinary quotation drops constructor and projection parameters.
   Reuse it only when the nested terms have none to reconstruct. *)
let rec nothing_dropped e kit term =
  let core = e.Session.core in
  Term.tick core;
  let depth = Term.depth core in
  Term.enter core;
  let result =
    match term with
    | Term.App (fn, argument) ->
        nothing_dropped e kit fn && nothing_dropped e kit argument
    | Term.Lam (_, body) -> nothing_dropped e kit body
    | Term.Def id ->
        id >= 0
        && (not (Session.Ids.mem e.session.fields id))
        && Quotation.free_parameters e kit id = 0
    | Term.Con id -> id >= 0 && (Term.constructor_info core id).parameters = 0
    | Term.Var _ | Term.Lit _ -> true
    | _ -> false
  in
  Term.restore_depth core depth;
  result

(* The first [count] arguments of [datatype] in the written type [source],
   which may be up to two transparent definitions away. Each has to stand
   for the value in [actual]. *)
let written_parameters (r : Tc_run.t) (ctx : Session.ctx) datatype count source
    actual =
  let e = r.e in
  let core = e.core in
  let rec find fuel source =
    Term.tick core;
    match Term.spine_view [] source with
    | Term.Def id, arguments
      when id = datatype && List.compare_length_with arguments count >= 0 ->
        Context.take count arguments
    | Term.Def id, arguments when fuel > 0 -> (
        match
          Reflected_clauses.restricted_clause ~alias:true e ctx.level [] id
            arguments
        with
        | Some body -> find (fuel - 1) body
        | None -> refuse r)
    | _ -> refuse r
  in
  let written = find 2 (Unify.instantiate_solved core ctx.level source) in
  let agrees written value =
    nothing_dropped e r.kit written
    && Unify.convertible core ctx.level (Session.eval e ctx written) value
  in
  if
    List.compare_lengths written actual <> 0
    || not (List.for_all2 agrees written actual)
  then refuse r;
  written

(* The reflected arguments of a constructor of type [signature]: the syntax
   of its [parameters], then a hole for each of its [fields], which are
   metavariables from [first] on. *)
let shown_arguments (r : Tc_run.t) ctx ~first signature parameters fields =
  let e = r.e and kit = r.kit in
  let core = e.core in
  let substitute = Quotation.substitute ~lambda_annotations:true core in
  let rec visit previous signature parameters fields shown =
    Term.tick core;
    match signature with
    | Term.Pi (binder, domain, body)
      when (not (binder.erased || binder.irrelevant))
           && binder.visibility <> Term.Instance -> (
        let domain =
          match substitute previous domain with
          | Term.App (Term.Lam (_, body), argument) ->
              substitute [ argument ] body
          | domain -> domain
        in
        let type_ = Session.eval e ctx domain in
        let next term parameters fields reflected =
          visit (term :: previous) body parameters fields
            (Quotation.arg kit binder reflected :: shown)
        in
        match (parameters, fields) with
        | parameter :: rest, _ -> (
            match
              Quotation.reflect_tc_term e ctx kit parameter (lazy type_)
            with
            | Some reflected -> next parameter rest fields reflected
            | None -> refuse r)
        | [], field :: rest -> (
            match Term.spine_view [] field with
            | Term.Meta meta, _
              when meta >= first && not (Term.meta_solved core meta) ->
                let hole =
                  Reflection_holes.local_hole r ctx field type_ (Some domain)
                in
                next field [] rest (Session.quote e ctx hole)
            | _ -> refuse r)
        | [], [] -> refuse r)
    | _ when parameters = [] && fields = [] -> List.rev shown
    | _ -> refuse r
  in
  visit [] signature parameters fields []

(* Reconstruct the hidden parameters of a constructor checked against
   a written datatype. Preserve unreduced arguments, including through
   a transparent definition with a single unsplit body. *)
let reconstructed (r : Tc_run.t) (ctx : Session.ctx) term type_ =
  let e = r.e and kit = r.kit in
  let core = e.core in
  let supplied = unknown_arguments r term in
  let visible = Queries.can_reflect r type_ in
  if not (visible || ruled_out_by_hole r ctx type_) then refuse r;
  let source = fst (Reflected_terms.type_of r ctx type_) in
  let expected = Session.eval e ctx source in
  let first = Term.meta_count core in
  let checked = Reflected_terms.unreflect r ctx term expected in
  if not visible then refuse r;
  match (Term.spine_view [] checked, Eval.force core expected) with
  | (Term.Con id, fields), Term.VDef (datatype, spine)
    when id >= 0 && datatype >= 0 ->
      let info = Term.constructor_info core id in
      if
        info.datatype <> datatype
        || Quotation.free_parameters e kit id <> 0
        || List.compare_length_with fields info.fields <> 0
        || List.compare_length_with supplied (info.parameters + info.fields)
           <> 0
        || Term.rewrite_rules_for core id <> []
      then refuse r;
      let parameters =
        Context.take info.parameters (Session.arguments_of_spine e spine)
        |> written_parameters r ctx datatype info.parameters source
      in
      let arguments =
        shown_arguments r ctx ~first (Term.global core id).type_ parameters
          fields
      in
      let name = Term.Lit (Term.Name (Term.Defined_name id)) in
      Session.eval e ctx
        (Quotation.construct kit.con [ name; Quotation.list kit arguments ])
  | _ -> refuse r

(* The only supported reconstruction is checkType on a constructor.
   A caller may surround this operation with inert normalisation and
   reduction settings. Reject every other computation. *)
let reconstruct (r : Tc_run.t) ctx flag computation =
  let e = r.e in
  let refuse () =
    Session.unsupported e r.token "this withReconstructed computation"
  in
  let rec inspect fuel value =
    Term.tick e.core;
    if fuel <= 0 then refuse ()
    else
      match Eval.force e.core value with
      | Term.VDef (id, spine) -> (
          match (List.assoc_opt id r.operations, Values.arguments r spine) with
          | Some "AGDATCMWITHNORMALISATION", [ _; _; flag; next ]
            when not (Queries.boolean r flag) ->
              inspect (fuel - 1) next
          | Some "AGDATCMWITHREDUCEDEFS", [ _; _; options; next ]
            when Declarations.exclusions r options = Tc_run.No_exclusions ->
              inspect (fuel - 1) next
          | Some "AGDATCMCHECKTYPE", [ term; type_ ] ->
              reconstructed r ctx term type_
          | _ -> refuse ())
      | _ -> refuse ()
  in
  if
    not
      (Queries.boolean r flag && Tc_run.unrestricted r && (not !(r.normalising))
     && Tc_run.plain_numbering r && Tc_run.at_origin r ctx)
  then refuse ();
  inspect 3 computation
