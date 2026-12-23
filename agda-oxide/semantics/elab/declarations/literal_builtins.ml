(* The types of literals and the constructors that build them. *)

let fail, bind, has_type = Builtin_request.(fail, bind, has_type)
let arrow, set_zero = Signature_terms.(arrow, set_zero)

(* [fromNat], [fromNeg] and [fromString] convert the literals that follow. *)
let converter (request : Builtin_request.t) kind =
  let e = request.state in
  match Builtin_request.entity request with
  | Some (Session.Global { id; prefix = 0; parameters = 0; _ }) ->
      Builtin_request.refuse_duplicate request request.builtin
        ~own:(Interface.literal_converter e.session.view kind >= 0)
        ~session:(Interface.literal_converter e.session.loaded kind >= 0);
      Session.note_literal_name e id request.name;
      Session.happened e (Interface.Literal_converter (kind, id))
  | Some (Session.Global _) ->
      Session.unsupported e request.token
        "a literal converter with module parameters"
  | _ -> fail request ("expected a defined name: " ^ request.name)

let natural (request : Builtin_request.t) =
  let e = request.state in
  let id, info, constructors = Builtin_request.datatype_with request ~count:2 in
  let zero = constructors.(0) and suc = constructors.(1) in
  let nat = Term.Def id in
  let standard =
    Builtin_request.closed_in_set request id info
    && has_type request zero nat
    && has_type request suc (arrow nat nat)
  in
  if not standard then
    fail request
      "NATURAL needs zero and successor constructors of a datatype in Set";
  let bind_role = Builtin_request.bind_role request in
  bind_role "NATURAL" id;
  bind_role "ZERO" zero;
  bind_role "SUC" suc;
  Term.bind_naturals e.core ~zero ~suc;
  Session.happened e (Interface.Naturals { zero; suc })

(* Agda's inductiveCheck inspects the reduced head of a type synonym. Keep
   the original name for INTEGER. Its representation alone grants neither
   integer constructor a primitive role. *)
let integer_synonym (request : Builtin_request.t) =
  let e = request.state in
  let core = e.core in
  let transparent id =
    match Term.global core id with
    | {
     Term.definition = Term.Function { tree = Some _; builtin = None; _ };
     sealed = false;
     _;
    } ->
        has_type request id set_zero
    | _ -> false
  in
  let applied = function Term.EApp _ -> true | Term.EProj _ -> false in
  let saturated_pair_of_constructors data spine =
    (not (Term.global core data).Term.sealed)
    &&
    match Session.datatype_of e data with
    | Some
        {
          Term.defined = true;
          record = false;
          constructors = [| _; _ |];
          parameters;
          indices;
          _;
        } ->
        List.compare_length_with spine (parameters + indices) = 0
        && List.for_all applied spine
    | _ -> false
  in
  match Builtin_request.entity request with
  | Some (Session.Global { id; prefix = 0; parameters = 0; _ })
    when transparent id -> (
      match Eval.force core (Eval.eval core [] (Term.Def id)) with
      | Term.VDef (data, spine) when saturated_pair_of_constructors data spine
        ->
          Some id
      | _ -> None)
  | _ -> None

let integer_datatype (request : Builtin_request.t) =
  let id, info = Builtin_request.datatype request in
  let nat =
    match Session.builtin request.state "NATURAL" with
    | Some nat -> Term.Def nat
    | None -> fail request "INTEGER needs the NATURAL builtin"
  in
  let from_natural constructor =
    has_type request constructor (arrow nat (Term.Def id))
  in
  let standard =
    (not info.Term.record)
    && Array.length info.constructors = 2
    && Builtin_request.closed_in_set request id info
    && Array.for_all from_natural info.constructors
  in
  if not standard then
    fail request "INTEGER needs two constructors from NATURAL";
  id

let integer request =
  bind request
    (match integer_synonym request with
    | Some id -> id
    | None -> integer_datatype request)

let boolean request =
  let id, info, constructors = Builtin_request.datatype_with request ~count:2 in
  let constant constructor = has_type request constructor (Term.Def id) in
  let standard =
    Builtin_request.closed_in_set request id info
    && Array.for_all constant constructors
  in
  if not standard then
    fail request "BOOL needs exactly two constant constructors in Set";
  bind request id

(* The two constructors of [parent] take the two [roles], one each. *)
let bind_one_of_two (request : Builtin_request.t) ~parent ~roles:(first, second)
    =
  let e = request.state in
  let id = Builtin_request.constructor request in
  let owner = (Session.constructor_of e id).Term.datatype in
  if Session.builtin e parent <> Some owner then
    fail request (request.builtin ^ " needs a constructor of " ^ parent);
  let other = if String.equal request.builtin first then second else first in
  if Session.builtin e other = Some id then
    fail request
      (Printf.sprintf "%s and %s need different constructors" first second);
  bind request id;
  id

let integer_constructor request =
  let roles = ("INTEGERPOS", "INTEGERNEGSUC") in
  ignore (bind_one_of_two request ~parent:"INTEGER" ~roles)

let truth_value (request : Builtin_request.t) value =
  let e = request.state in
  let id = bind_one_of_two request ~parent:"BOOL" ~roles:("TRUE", "FALSE") in
  Term.bind_boolean e.core ~value id;
  Session.happened e (Interface.Boolean { value; constructor = id })

(* CHAR, STRING and WORD64 name either their primitive type, perhaps through
   a synonym, or a postulate in [Set]. *)
let primitive_type (request : Builtin_request.t) primitive =
  let core = request.state.core in
  let definition = Builtin_request.definition request in
  let id =
    match Builtin_request.global request with
    | Some id -> id
    | None -> fail request ("expected a type: " ^ request.name)
  in
  match Eval.force core (Eval.eval core [] (Term.Def id)) with
  | Term.VDef (reduced, []) when definition reduced = Term.Primitive primitive
    ->
      bind request reduced
  | _ when definition id <> Term.Axiom ->
      fail request (request.builtin ^ " needs its primitive type")
  | _ when not (has_type request id set_zero) ->
      fail request (request.builtin ^ " needs a postulate of type Set")
  | _ -> bind request id
