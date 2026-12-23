(* Agda's [withReduceDefs] and [onlyReduceDefs]: which definitions a run may
   not unfold, and what it may still do without them. *)

module Values = Reflection_values
module Terms = Reflected_terms
module Clauses = Restricted_clauses

let refuse (r : Tc_run.t) =
  Session.unsupported r.e r.token "restricted definition reduction"

(* The functions that one run can exclude. *)
let limit = 17
let within_limit ids = List.compare_length_with ids (limit - 1) < 0

(* Proper field access is a projection elimination. Suppressing a
   definition's unfolding does not suppress record beta. *)
let exclude_field (r : Tc_run.t) (seen : Tc_run.exclusions) id :
    Tc_run.exclusions =
  match seen with
  | No_exclusions -> One_exclusion id
  | One_exclusion prior when prior = id -> seen
  | One_exclusion _ | Several_exclusions -> Several_exclusions
  | Functions ids when within_limit ids && Clauses.arithmetic r.e (id :: ids) ->
      Functions (id :: ids)
  | Functions _ -> refuse r

let exclude_function (r : Tc_run.t) (seen : Tc_run.exclusions) id :
    Tc_run.exclusions =
  match seen with
  | No_exclusions -> Functions [ id ]
  | Functions ids when within_limit ids -> Functions (id :: ids)
  | _ -> refuse r

(* Only accept original names without rewrite rules: the relevant fields of
   records, and functions with clauses. *)
let exclude (r : Tc_run.t) seen item =
  let e = r.e in
  let id = Values.name r item in
  let global = Term.global e.core id in
  let original =
    match Values.view r item with
    | Term.VLit (Term.Name (Term.Defined_name _)) ->
        Term.rewrite_rules_for e.core id = []
    | _ -> false
  in
  let is_field (record, field) =
    match global.projection_status with
    | Term.Projection_at _ ->
        (Term.datatype_info e.core record).projections.(field) = id
    | _ -> false
  in
  let is_function =
    match global.definition with
    | Term.Function { tree = Some _; builtin; _ } -> (
        match builtin with
        | None | Some (Term.Nat_plus | Term.Nat_times) -> true
        | Some _ -> false)
    | _ -> false
  in
  match Session.Ids.find_opt e.session.fields id with
  | Some slot when original && is_field slot -> exclude_field r seen id
  | None when original && is_function -> exclude_function r seen id
  | _ ->
      Session.unsupported e r.token
        ("restricted definition reduction for " ^ global.name)

(* The definitions that a reflected pair of a flag and names excludes. *)
let read (r : Tc_run.t) options =
  let rec names seen value =
    Term.tick r.e.core;
    match Values.view r value with
    | Term.VCon (nil, []) when nil = r.kit.nil -> seen
    | Term.VCon (cons, [ item; rest ]) when cons = r.kit.cons ->
        let seen = exclude r seen (Values.operand r item) in
        names seen (Values.operand r rest)
    | _ -> refuse r
  in
  match Values.view r options with
  | Term.VCon (pair, [ flag; excluded ]) when pair = Values.sigma_pair r -> (
      match Values.view r (Values.operand r flag) with
      | Term.VCon (id, []) when id = Values.need r.e r.token "FALSE" ->
          names Tc_run.No_exclusions (Values.operand r excluded)
      | _ -> refuse r)
  | value -> Values.non_canonical r ~value "definition reduction options"

let names (r : Tc_run.t) ctx =
  match r.excluded with
  | No_exclusions -> Term.VCon (r.kit.nil, [])
  | Functions _ -> refuse r
  | One_exclusion id ->
      Session.eval r.e ctx
        (Quotation.list r.kit [ Term.Lit (Term.Name (Term.Defined_name id)) ])
  | Several_exclusions ->
      Session.unsupported r.e r.token
        "the order of multiple excluded projections"

(* Refuse an operation whose result could depend on an excluded function. *)
let check_operation (r : Tc_run.t) operation =
  match r.excluded with
  | Functions ids -> (
      match operation with
      | Some "AGDATCMINFERTYPE" when !(r.normalising) -> refuse r
      | Some
          ( "AGDATCMRETURN" | "AGDATCMBIND" | "AGDATCMUNIFY"
          | "AGDATCMINFERTYPE" | "AGDATCMREDUCE" | "AGDATCMTYPEERROR"
          | "AGDATCMCATCHERROR" | "AGDATCMWITHREDUCEDEFS" ) ->
          ()
      | Some
          ( "AGDATCMCHECKTYPE" | "AGDATCMDEBUGPRINT" | "AGDATCMNOCONSTRAINTS"
          | "AGDATCMUNQUOTETERM" | "AGDATCMQUOTETERM" )
        when (not !(r.normalising)) && Clauses.arithmetic r.e ids ->
          ()
      | _ ->
          Session.unsupported r.e r.token
            ("restricted definition reduction in "
            ^ Option.value ~default:"unknown" operation))
  | _ -> ()

(* Only a fresh goal, or a path already equal to the other side, can be
   unified without unfolding an excluded function. *)
let check_hole ?unifying (r : Tc_run.t) term =
  let fresh_goal () =
    match Term.spine_view [] term with
    | Term.Meta meta, _ ->
        (not (Term.meta_solved r.e.core meta))
        && Session.Generated.mem meta !(r.holes)
    | _ -> false
  in
  let same_path ids =
    match unifying with
    | Some (level, other) -> Clauses.same_path r level ids term other
    | None -> false
  in
  match r.excluded with
  | Functions ids when not (fresh_goal () || same_path ids) ->
      Session.unsupported r.e r.token
        "restricted definition reduction outside a fresh goal"
  | _ -> ()

(* The head of a reduction that leaves the excluded definitions folded. *)
let head (r : Tc_run.t) ctx source checked type_ =
  let visible () = Reflection_queries.can_reflect r source in
  match r.excluded with
  | Functions ids -> (
      let restricted =
        if visible () then Terms.restricted_syntax r ctx checked type_ ids
        else Terms.restricted_application r ctx source ids
      in
      match restricted with Some _ -> restricted | None -> refuse r)
  | (One_exclusion _ | Several_exclusions) when visible () ->
      Terms.restricted_path r ctx checked (lazy type_)
  | _ -> None
