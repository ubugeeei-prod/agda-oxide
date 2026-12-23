(* One pragma [{-# BUILTIN builtin name #-}]: the role to fill and the
   declaration that fills it. *)
type t = { state : Session.state; token : int; builtin : string; name : string }

let fail request message = Session.fail request.state request.token message

let in_embedded_module (e : Session.state) =
  String.starts_with ~prefix:"<builtin>/" e.path

(* Session-wide lookups. *)

let known request role =
  match Session.builtin request.state role with
  | Some id -> id
  | None ->
      fail request
        (Printf.sprintf "the builtin %s must be bound before %s" role
           request.builtin)

let has_type request id signature =
  Signature_terms.has_type request.state.core id signature

let definition request id = (Term.global request.state.core id).Term.definition

(* The declaration that the pragma names. *)

let entity request =
  match Scope.find request.state.scope request.name with
  | Some { entity; _ } -> Some entity
  | None -> None

let global request =
  match entity request with
  | Some (Session.Global { id; _ }) -> Some id
  | _ -> None

let global_in_scope request =
  match global request with
  | Some id -> id
  | None -> fail request ("not in scope: " ^ request.name)

let postulate request ~otherwise =
  match global request with
  | Some id when definition request id = Term.Axiom -> id
  | _ -> fail request otherwise

let constructor request =
  match entity request with
  | Some (Session.Constructors [ { Session.constructor; _ } ]) -> constructor
  | _ -> fail request ("expected a constructor: " ^ request.name)

let datatype request =
  let declared =
    match global request with
    | None -> None
    | Some id ->
        Option.map
          (fun info -> (id, info))
          (Session.datatype_of request.state id)
  in
  match declared with
  | Some declared -> declared
  | None -> fail request ("expected a datatype: " ^ request.name)

(* A datatype with [count] constructors. Agda orders them by their numbers
   of fields before giving them their roles. *)
let datatype_with request ~count =
  let id, info = datatype request in
  if info.Term.record || Array.length info.constructors <> count then
    fail request
      (Printf.sprintf "%s needs exactly %s constructors" request.builtin
         (if count = 2 then "two" else string_of_int count));
  let fields constructor =
    (Session.constructor_of request.state constructor).Term.fields
  in
  let constructors = Array.copy info.constructors in
  Array.stable_sort
    (fun left right -> Int.compare (fields left) (fields right))
    constructors;
  (id, info, constructors)

let closed_in_set request id (info : Term.datatype) =
  info.parameters = 0 && info.indices = 0
  && has_type request id Signature_terms.set_zero

(* Agda binds each builtin once in a session: among the module and
   everything it imports, and among the modules that the session checked
   before it, which it sees although it does not import them. A session
   therefore never holds two bindings of a builtin, and the kernel folds
   every literal by the one binding. *)
let refuse_duplicate request role ~own ~session =
  if own || (session && not (Session.library_module request.state)) then
    fail request ("duplicate binding for builtin " ^ role);
  if session then raise (Session.Duplicate_builtin role)

let bind_role request role id =
  let e = request.state in
  refuse_duplicate request role
    ~own:(Interface.bound e.session.view role <> None)
    ~session:(Session.builtin e role <> None);
  Option.iter
    (fun navigation ->
      Resolutions.pragma_name navigation request.token request.name
        (Resolutions.Global id))
    e.navigation;
  Session.happened e (Interface.Bound (role, id))

let bind request id = bind_role request request.builtin id
