(* The type of a constructor that a trial asks for and then discards. Its
   parameters are fresh, but the number of its fields can still be shown. *)

(* The parameters and fields of a constructor whose telescope is shown. *)
let largest_parameters = 16
let largest_fields = 32

(* A constructor of a complete datatype without indices, where neither is
   sealed or rewritten. *)
let has_plain_telescope (r : Tc_run.t) id =
  let core = r.e.core in
  let plain id =
    id < core.scope.completed_globals
    && (not (Term.global core id).sealed)
    && Term.rewrite_rules_for core id = []
  in
  id >= 0 && plain id
  &&
  let info = Term.constructor_info core id in
  let datatype = Term.datatype_info core info.datatype in
  info.parameters > 0
  && info.parameters <= largest_parameters
  && info.fields > 0
  && info.fields <= largest_fields
  && datatype.defined && datatype.indices = 0
  && datatype.parameters = info.parameters
  && plain info.datatype

(* The reflected telescope of a constructor's fields, with every type and the
   datatype's arguments unavailable. *)
let shape (r : Tc_run.t) (info : Term.constructor) type_ =
  let kit = r.kit and unavailable = Term.Def Term.erased in
  let rec visit fields type_ =
    Term.tick r.e.core;
    match type_ with
    | Term.Pi (binder, _, body) when fields > 0 ->
        Option.map
          (fun rest ->
            Quotation.construct kit.pi
              [
                Quotation.arg kit binder unavailable;
                Quotation.abstraction kit binder rest;
              ])
          (visit (fields - 1) body)
    | _ when fields = 0 -> (
        match Term.spine_view [] type_ with
        | Term.Def id, arguments
          when id = info.datatype
               && List.compare_length_with arguments info.parameters = 0 ->
            let name = Term.Lit (Term.Name (Term.Defined_name id)) in
            Some (Quotation.construct kit.def [ name; unavailable ])
        | _ -> None)
    | _ -> None
  in
  visit info.fields type_

(* The withheld answer [result] for the type of the constructor [checked],
   whose parameters are the metavariables after [first]. *)
let withheld_type (r : Tc_run.t) (ctx : Session.ctx) checked type_ result =
  let core = r.e.core in
  match (checked, type_, result) with
  | ( Term.Con id,
      Term.VFlex (first, _),
      Term.VDef
        (head, [ Term.EApp { operand_raw = Term.VLit (Term.Metavariable key) } ])
    )
    when head = Term.erased && has_plain_telescope r id
         && Term.meta_solved core first -> (
      let info = Term.constructor_info core id in
      match Hashtbl.find_opt r.stand_ins key with
      | Some (term, _, level, Tc_run.Original_context)
        when level = ctx.level
             && Term.meta_count core = first + 1 + info.parameters ->
          Option.map (fun view -> (first, view)) (shape r info term)
      | _ -> None)
  | _ -> None

(* A constructor with inferred parameters may be queried for its
   remaining telescope in a speculative normalisation. Save no trial
   terms in the answer. The argument types and the result's argument
   list stay unavailable to the tactic. *)
let closed_type (r : Tc_run.t) ctx checked type_ sort ~normalising =
  let e = r.e in
  let result =
    Reflection_domains.closed r ctx checked type_ sort ~normalising
  in
  let discarded_query =
    r.speculating && normalising && !(r.catching) = 1 && (not r.handled)
    && (not r.strict) && Tc_run.unrestricted r && Tc_run.plain_numbering r
    && Tc_run.at_origin r ctx
    && not (Eval.rewriting_active e.core)
  in
  if discarded_query then
    withheld_type r ctx checked type_ result
    |> Option.iter (fun (first, view) ->
           let telescope =
             Tc_run.Telescope
               (result, view, Term.meta_count e.core, e.obligations)
           in
           r.local_domains :=
             Session.Generated.add first telescope !(r.local_domains));
  result
