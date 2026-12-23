(* The datatypes and records whose shape Agda fixes: LIST, MAYBE, UNIT, SIGMA
   and EQUALITY. Only a declaration of exactly that shape is bound. *)

let fail, bind, has_type = Builtin_request.(fail, bind, has_type)

let var, apply, set, level, set_zero =
  Signature_terms.(var, apply, set, level, set_zero)

let explicit, implicit, arrow = Signature_terms.(explicit, implicit, arrow)

(* How a container [D] takes its element type [A]. *)
type container = {
  signature : Term.term;  (** the type of [D] *)
  quantify : Term.term -> Term.term;
      (** bind the parameters of [D] in front of a constructor's type *)
  applied : int -> Term.term;
      (** [D] applied to its parameters, under some further binders *)
}

let container id (info : Term.datatype) =
  let data = Term.Def id in
  match info.parameters with
  | 2 ->
      (* [D : {a : Level} (A : Set a) → Set a], as in Agda.Builtin. *)
      Some
        {
          signature =
            implicit "a" level @@ explicit "A" (set (var 0)) @@ set (var 1);
          quantify =
            (fun body ->
              implicit "a" level @@ implicit "A" (set (var 0)) @@ body);
          applied = (fun under -> apply data [ var (under + 1); var under ]);
        }
  | 1 ->
      (* [D : (A : Set) → Set] *)
      Some
        {
          signature = explicit "A" set_zero set_zero;
          quantify = (fun body -> implicit "A" set_zero body);
          applied = (fun under -> apply data [ var under ]);
        }
  | _ -> None

(* Each of [bodies] gives a constructor's type below the parameters from the
   applied container. The element type is [var 0] directly below them. *)
let element_container request id (info : Term.datatype) constructors bodies =
  match container id info with
  | None -> false
  | Some { signature; quantify; applied } ->
      let fits constructor body =
        has_type request constructor (quantify (body applied))
      in
      info.indices = 0 && (not info.record)
      && has_type request id signature
      && List.for_all2 fits (Array.to_list constructors) bodies

let bind_container request bodies ~expected =
  let id, info, constructors = Builtin_request.datatype_with request ~count:2 in
  if not (element_container request id info constructors bodies) then
    fail request expected;
  bind request id

let list request =
  bind_container request
    [
      (fun applied -> applied 0);
      (fun applied -> arrow (var 0) @@ arrow (applied 1) @@ applied 2);
    ]
    ~expected:
      "LIST needs [] : List A and _∷_ : A → List A → List A for List {a} (A : \
       Set a) : Set a or List (A : Set) : Set"

let maybe request =
  bind_container request
    [ (fun applied -> applied 0); (fun applied -> arrow (var 0) @@ applied 1) ]
    ~expected:
      "MAYBE needs nothing : Maybe A and just : A → Maybe A for Maybe {a} (A : \
       Set a) : Set a or Maybe (A : Set) : Set"

let constructor_fields (request : Builtin_request.t) id =
  (Session.constructor_of request.state id).Term.fields

let unit request =
  let id, info = Builtin_request.datatype request in
  match info.Term.constructors with
  | [| unit |]
    when info.record
         && Builtin_request.closed_in_set request id info
         && constructor_fields request unit = 0 ->
      bind request id
  | _ -> fail request "UNIT needs a record type in Set with no fields"

(* The fields must be the pair that [primStringUncons] builds. *)
let sigma request =
  let id, info = Builtin_request.datatype request in
  match info.Term.constructors with
  | [| pair |]
    when info.record && info.parameters = 4 && info.indices = 0
         && constructor_fields request pair = 2
         && has_type request id Signature_terms.sigma_type
         && has_type request pair
              (Signature_terms.pair_constructor_type (Term.Def id)) ->
      bind request id
  | _ ->
      fail request
        "SIGMA needs a record type with two fields of type {a b : Level} (A : \
         Set a) → (A → Set b) → Set (a ⊔ b)"

(* Agda's own condition on an EQUALITY binding, from [bindBuiltinEquality]:
   a datatype whose type ends in [(x y : A) → Set _], with one constructor
   that takes at most one argument of the last parameter's type and relates
   the last variable in scope to itself. *)
let equality_problem (request : Builtin_request.t) id (info : Term.datatype) =
  let core = request.state.core in
  (* The binder count, the domains from last to first, and the target. *)
  let telescope id =
    let rec walk size domains type_ =
      match Eval.force core type_ with
      | Term.VPi (_, domain, body) ->
          walk (size + 1) (domain :: domains)
            (Eval.instantiate core body (Term.VRigid (size, [])))
      | target -> (size, domains, target)
    in
    walk 0 [] (Term.global core id).Term.type_value
  in
  let is_variable level value =
    match Eval.force core value with
    | Term.VRigid (found, []) -> found = level
    | _ -> false
  in
  let is_operand level operand =
    is_variable level (Eval.force_operand core operand)
  in
  let homogeneous_relation =
    match telescope id with
    | size, right :: left :: _, _ ->
        is_variable (size - 3) left && is_variable (size - 3) right
    | _ -> false
  in
  let reflexive constructor =
    let size, domains, target = telescope constructor in
    let arguments_fit =
      match size - info.parameters with
      | 0 -> true
      | 1 -> is_variable (size - 2) (List.hd domains)
      | _ -> false
    in
    arguments_fit
    &&
    match target with
    (* A spine lists the last argument first. *)
    | Term.VDef (_, Term.EApp right :: Term.EApp left :: _) ->
        is_operand (size - 1) left && is_operand (size - 1) right
    | _ -> false
  in
  if not homogeneous_relation then
    Some "the type of EQUALITY must be a polymorphic relation"
  else if info.record then
    Some "EQUALITY must be a data type with a single constructor"
  else if not (reflexive info.constructors.(0)) then
    Some "wrong type of constructor of EQUALITY"
  else None

let equality request =
  let id, info = Builtin_request.datatype request in
  if Array.length info.Term.constructors <> 1 then
    fail request "EQUALITY needs a datatype with exactly one constructor";
  Option.iter (fail request) (equality_problem request id info);
  bind request id;
  Builtin_request.bind_role request "REFL" info.constructors.(0)
