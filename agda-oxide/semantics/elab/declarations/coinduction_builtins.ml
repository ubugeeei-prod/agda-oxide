(* Musical coinduction. Agda binds three postulates and then redefines them:
   [∞] becomes a coinductive record without eta whose constructor is [♯_]
   and whose one field is [♭], so [♭ (♯ x)] reduces to [x]. An application
   [♯ e] is checked as a fresh definition by copatterns (see
   [Expression]), so [e] is not evaluated until it is forced. *)

let var, apply, set, level = Signature_terms.(var, apply, set, level)
let explicit, implicit, arrow = Signature_terms.(explicit, implicit, arrow)

let postulate (request : Builtin_request.t) signature =
  let id =
    Builtin_request.postulate request
      ~otherwise:("the builtin " ^ request.builtin ^ " must be a postulate")
  in
  if not (Builtin_request.has_type request id signature) then
    Builtin_request.fail request
      (Printf.sprintf "the builtin %s does not have the type Agda gives it"
         request.builtin);
  id

let define (request : Builtin_request.t) id definition =
  (Term.global request.state.core id).Term.definition <- definition

(* [∞ : {a : Level} (A : Set a) → Set a] *)
let infinity request =
  let signature =
    implicit "a" level @@ explicit "A" (set (var 0)) @@ set (var 1)
  in
  Builtin_request.bind request (postulate request signature)

(* [♯_ : {a : Level} {A : Set a} → A → ∞ A] *)
let sharp (request : Builtin_request.t) =
  let session = request.state.session in
  let infinity = Builtin_request.known request "INFINITY" in
  let id =
    postulate request
      (implicit "a" level
      @@ implicit "A" (set (var 0))
      @@ arrow (var 0)
      @@ apply (Term.Def infinity) [ var 2; var 1 ])
  in
  define request infinity
    (Term.Datatype
       {
         parameters = 2;
         indices = 0;
         constructors = [| id |];
         record = true;
         eta = false;
         projections = [||];
         transport_parameters = [||];
         irrelevant = [||];
         positive = [| true; true |];
         defined = true;
       });
  define request id
    (Term.Constructor
       {
         datatype = infinity;
         ordinal = 0;
         parameters = 2;
         fields = 1;
         index_fields = None;
       });
  Session.Ids.replace session.coinductive infinity ();
  Session.Ids.replace session.unmatchable infinity ();
  Builtin_request.bind request id

(* [♭ : {a : Level} {A : Set a} → ∞ A → A] *)
let flat (request : Builtin_request.t) =
  let session = request.state.session in
  let infinity = Builtin_request.known request "INFINITY" in
  ignore (Builtin_request.known request "SHARP");
  let id =
    postulate request
      (implicit "a" level
      @@ implicit "A" (set (var 0))
      @@ arrow (apply (Term.Def infinity) [ var 1; var 0 ])
      @@ var 1)
  in
  let first_field = Term.Body (Term.Proj (var 0, 0, id)) in
  define request id
    (Term.Function
       {
         tree = Some (Term.Bind (Term.Bind (Term.Bind first_field)));
         constant = None;
         builtin = None;
       });
  let info = Term.datatype_info request.state.core infinity in
  info.projections <- [| id |];
  info.irrelevant <- [| false |];
  Session.Ids.replace session.fields id (infinity, 0);
  Session.Ids.replace session.field_names id ();
  Builtin_request.bind request id
