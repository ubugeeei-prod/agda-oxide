module Metavariables = Unify_metavariables

(* Whether a spine is [count] arguments and nothing else. *)
let rec applied st count = function
  | [] -> count = 0
  | Term.EApp _ :: rest when count > 0 ->
      Term.tick st;
      applied st (count - 1) rest
  | _ -> false

(* The type of a record constructor at the parameters in [spine], a telescope
   of its fields. *)
let record_fields st constructor spine =
  let rec parameters type_ = function
    | [] -> type_
    | Term.EApp value :: rest -> (
        let value = Eval.force_operand st value in
        Term.tick st;
        match Eval.force st type_ with
        | Term.VPi (_, _, codomain) ->
            parameters (Eval.instantiate st codomain value) rest
        | _ -> raise (Term.Internal "record parameter telescope"))
    | Term.EProj _ :: _ -> raise (Term.Internal "record parameter projection")
  in
  parameters (Term.global st constructor).Term.type_value (List.rev spine)

(* Eta makes all values of a record equal when every relevant field is
   itself a singleton, as in [Lift ℓ ⊤]. Open dependent fields and function
   results with fresh variables. Stop at recursive record types. *)
let eta_unit_type st level type_ =
  let rec check level (seen @ local) type_ =
    match Eval.force st type_ with
    | Term.VPi (_, _, codomain) ->
        Term.tick st;
        Term.enter st;
        let result =
          check (level + 1) seen
            (Eval.instantiate st codomain (Term.VRigid (level, [])))
        in
        st.Term.depth <- st.depth - 1;
        result
    | Term.VDef (id, spine) -> (
        match (Term.global st id).Term.definition with
        | Term.Datatype
            {
              Term.record = true;
              Term.eta = true;
              Term.defined = true;
              Term.indices = 0;
              Term.constructors = [| constructor |];
              Term.projections;
              Term.irrelevant;
              Term.parameters;
              _;
            }
          when Array.length projections = Array.length irrelevant
               && applied st parameters spine ->
            if
              Array.for_all
                (fun field ->
                  Term.tick st;
                  field)
                irrelevant
            then true
            else if Metavariables.contains st id seen then false
            else
              let type_ = record_fields st constructor spine in
              Term.enter st;
              let seen = stack_ (id :: seen) in
              let result = fields level seen irrelevant 0 type_ in
              st.depth <- st.depth - 1;
              result
        | _ -> false)
    | _ -> false
  and fields level (seen @ local) irrelevant index type_ =
    if index = Array.length irrelevant then true
    else (
      Term.tick st;
      match Eval.force st type_ with
      | Term.VPi (_, domain, codomain) ->
          (irrelevant.(index) || check level seen domain)
          && fields (level + 1) seen irrelevant (index + 1)
               (Eval.instantiate st codomain (Term.VRigid (level, [])))
      | _ -> raise (Term.Internal "record field telescope"))
  in
  check level [] type_

(* The unique inhabitant needs only introductions: record constructors and
   lambdas. Use the same fresh variables as the singleton test for dependent
   field types. The resulting terms do not refer to those variables. *)
let singleton_term st level type_ =
  let rec construct level type_ =
    Term.tick st;
    Term.enter st;
    let term =
      match Eval.force st type_ with
      | Term.VPi (binder, _, codomain) ->
          Term.Lam
            ( binder,
              construct (level + 1)
                (Eval.instantiate st codomain (Term.VRigid (level, []))) )
      | Term.VDef (id, spine) ->
          let info = Term.datatype_info st id in
          let constructor = info.Term.constructors.(0) in
          fields level info.irrelevant 0
            (record_fields st constructor spine)
            (Term.Con constructor)
      | _ -> raise (Term.Internal "singleton type")
    in
    st.Term.depth <- st.depth - 1;
    term
  and fields level irrelevant index type_ term =
    if index = Array.length irrelevant then term
    else (
      Term.tick st;
      match Eval.force st type_ with
      | Term.VPi (_, domain, codomain) ->
          let field =
            if irrelevant.(index) then Term.Def Term.erased
            else construct level domain
          in
          fields (level + 1) irrelevant (index + 1)
            (Eval.instantiate st codomain (Term.VRigid (level, [])))
            (Term.App (term, field))
      | _ -> raise (Term.Internal "record field telescope"))
  in
  if eta_unit_type st level type_ then Some (construct level type_) else None

(* Whether [type_] is a proposition: a neutral type whose head's type, applied
   to its arguments, ends in [Prop ℓ] or [Propω]. *)
let proposition st ~(variable_type @ local) level type_ =
  let rec result type_ = function
    | [] -> Some type_
    | Term.EApp argument :: rest -> (
        let argument = Eval.force_operand st argument in
        Term.tick st;
        match Eval.force st type_ with
        | Term.VPi (_, _, codomain) ->
            result (Eval.instantiate st codomain argument) rest
        | _ -> None)
    | Term.EProj _ :: _ -> None
  in
  let ends_in_prop head_type spine =
    match result head_type (List.rev spine) with
    | Some type_ -> (
        match Eval.force st type_ with
        | Term.VSort (Term.VProposition _ | Term.VProposition_omega _) -> true
        | _ -> false)
    | None -> false
  in
  match Eval.force st type_ with
  | Term.VDef (id, spine) | Term.VBlocked (id, spine, _) ->
      ends_in_prop (Term.global st id).Term.type_value spine
  | Term.VRigid (variable, spine) when variable >= 0 && variable < level ->
      ends_in_prop (variable_type variable) spine
  | _ -> false

(* A record type with eta whose parameters are all given. *)
let eta_record_type st id spine =
  match (Term.global st id).Term.definition with
  | Term.Datatype
      {
        Term.record = true;
        Term.eta = true;
        Term.defined = true;
        Term.indices = 0;
        Term.constructors = [| _ |];
        Term.projections;
        Term.irrelevant;
        Term.parameters;
        _;
      } ->
      Array.length projections = Array.length irrelevant
      && applied st parameters spine
  | _ -> false
