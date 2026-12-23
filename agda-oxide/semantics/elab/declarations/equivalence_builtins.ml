(* The cubical builtins above the interval: homogeneous paths, equivalences,
   and the proof that transport is one. *)

let fail = Builtin_request.fail
let has_type = Builtin_request.has_type

let require_cubical (request : Builtin_request.t) message =
  if Options.cubical request.state.options = `None then fail request message

(* Agda.Builtin.Cubical.Path, embedded verbatim, defines [_≡_] as
   [PathP (λ i → A)]. *)
let homogeneous_path (request : Builtin_request.t) =
  let e = request.state in
  require_cubical request "the PATH builtin needs --cubical or --erased-cubical";
  if not (String.equal e.qualifier "Agda.Builtin.Cubical.Path") then
    Session.unsupported e request.token
      "a PATH builtin outside Agda.Builtin.Cubical.Path";
  Builtin_request.(bind request (global_in_scope request))

let named_global request =
  match Builtin_request.entity request with
  | Some (Session.Global { id; prefix = 0; _ }) -> id
  | Some (Session.Global _) ->
      fail request "The BUILTIN pragma cannot appear inside a bound context"
  | _ -> fail request ("not in scope: " ^ request.name)

let require_checked_function (request : Builtin_request.t) id =
  let session = request.state.session in
  match Builtin_request.definition request id with
  | Term.Function { tree = Some _; _ }
    when not
           (Session.Ids.mem session.irrelevant id
           || Session.Ids.mem session.erased id) ->
      ()
  | _ -> fail request (request.builtin ^ " needs a checked function")

(* The embedded module [owner] declares the builtin verbatim. Any other
   module must supply a function of the same type. *)
let checked_global (request : Builtin_request.t) ~owner fits =
  let e = request.state in
  let id = named_global request in
  if String.equal e.qualifier owner then
    Cubical_signatures.require_embedded e request.token request.builtin owner
  else (
    require_cubical request (request.builtin ^ " requires cubical mode");
    if not (fits id) then
      fail request (request.builtin ^ " does not have the type of the builtin");
    require_checked_function request id);
  id

let equivalence (request : Builtin_request.t) role =
  let e = request.state in
  let fits id =
    let required = Cubical_signatures.equivalence_type e request.token role in
    if role = `Forward && Session.Ids.mem e.session.fields id then
      Cubical_signatures.equivalence_projection e id required
    else has_type request id required
  in
  Builtin_request.bind request
    (checked_global request ~owner:"Agda.Builtin.Cubical.Equiv" fits)

let transport_proof (request : Builtin_request.t) =
  let e = request.state in
  let owner = "Agda.Builtin.Cubical.HCompU" in
  let id =
    checked_global request ~owner (fun id ->
        has_type request id
          (Cubical_signatures.transport_proof_type e request.token))
  in
  Builtin_request.bind request id;
  e.core.transp_proof <- true;
  if String.equal e.qualifier owner then
    let known = Cubical_signatures.builtin_id e request.token in
    match (Term.datatype_info e.core (known "SIGMA")).projections with
    | [| fibre_point; fibre_path |] ->
        e.core.universe_kit <-
          Some
            {
              witness = id;
              unglue_u = known "prim^unglueU";
              sub_in = known "SUBIN";
              fibre_point;
              fibre_path;
              extension = None;
            }
    | _ -> fail request "transpProof needs the standard SIGMA shape"

(* Only the embedded equivalence proof supplies the extension used to
   compute a transport with a partial Glue endpoint. *)
let bind_kan (e : Session.state) token name id =
  Session.happened e (Interface.Bound (name, id));
  match e.core.universe_kit with
  | Some kit
    when String.equal name "prim^unglue"
         && String.equal e.qualifier "Agda.Builtin.Cubical.Glue" -> (
      let known = Cubical_signatures.builtin_id e token in
      let sigma = known "SIGMA" in
      match (Term.datatype_info e.core sigma).constructors with
      | [| pair |] ->
          let extension =
            Some
              {
                Term.unglue = id;
                sub_out = known "primSubOut";
                equiv_proof = known "EQUIVPROOF";
                sigma;
                pair;
              }
          in
          e.core.universe_kit <- Some { kit with extension }
      | _ -> Session.fail e token "prim^unglue needs the standard SIGMA shape")
  | _ -> ()
