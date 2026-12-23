(* The builtins of Agda.Primitive.Cubical and Agda.Builtin.Cubical.Sub.
   Upstream binds them only under a cubical mode, and it loads those modules
   before every cubical module, so binding them anywhere else repeats the
   binding. agx embeds the modules verbatim, so the postulates they bind have
   upstream's types. *)

let fail = Builtin_request.fail
let var, apply, set, level = Signature_terms.(var, apply, set, level)
let explicit, implicit, arrow = Signature_terms.(explicit, implicit, arrow)
let strict_set = Signature_terms.strict_set

let require_home (request : Builtin_request.t) =
  let e = request.state and role = request.builtin in
  if Options.cubical e.options = `None then
    fail request ("the " ^ role ^ " builtin needs --cubical or --erased-cubical");
  let home =
    match role with
    | "SUB" | "SUBIN" -> "Agda.Builtin.Cubical.Sub"
    | _ -> "Agda.Primitive.Cubical"
  in
  if not (String.equal e.qualifier home) then
    fail request
      ("Duplicate binding for built-in thing " ^ role ^ ", previous binding to "
     ^ home);
  if Interface.bound e.session.view role <> None then
    fail request ("duplicate binding for builtin " ^ role)

let bound (request : Builtin_request.t) role =
  match Session.builtin request.state role with
  | Some id -> Term.Def id
  | None -> fail request (request.builtin ^ " needs the " ^ role ^ " builtin")

let record (request : Builtin_request.t) id =
  Session.happened request.state (Interface.Bound (request.builtin, id))

let update_faces (request : Builtin_request.t) update =
  let core = request.state.core in
  core.faces <- update core.faces

(* The builtins that introduce their names: the sort [IUniv], the interval
   [I], its endpoints, [IsOne], and the partial element types. *)

let introduce (request : Builtin_request.t) type_ definition =
  let e = request.state in
  let id =
    Term.add_global e.core
      ~name:(Session.qualified e request.name)
      ~type_
      ~type_value:(Eval.eval e.core [] type_)
      definition
  in
  Session.declare e request.name (Session.global_entity id 0 0);
  id

let declare request type_ definition =
  record request (introduce request type_ definition)

let start_declaration (request : Builtin_request.t) =
  require_home request;
  Session.fresh request.state request.token request.name Session.Definition

let interval_universe (request : Builtin_request.t) =
  start_declaration request;
  Session.declare request.state request.name
    (Session.Sort_name Session.Interval_universe_name)

let interval request =
  start_declaration request;
  declare request (Term.Sort Term.Interval_universe)
    (Term.Primitive Term.Interval_type)

(* Conversion compares partial elements and paths by the endpoints and by
   [IsOne] and [PathP]. *)
let endpoint request primitive set_endpoint =
  start_declaration request;
  let id =
    introduce request (bound request "INTERVAL") (Term.Primitive primitive)
  in
  update_faces request (fun faces ->
      { faces with Term.endpoints = set_endpoint faces.Term.endpoints id });
  record request id

let interval_zero request =
  endpoint request Term.Interval_zero (fun endpoints zero ->
      { endpoints with Term.zero })

let interval_one request =
  endpoint request Term.Interval_one (fun endpoints one ->
      { endpoints with Term.one })

(* [IsOne : I → SSet] *)
let is_one request =
  start_declaration request;
  let id =
    introduce request
      (arrow (bound request "INTERVAL") (strict_set Signature_terms.zero))
      Term.Axiom
  in
  update_faces request (fun faces -> { faces with Term.is_one = id });
  record request id

(* [.(o : IsOne face) → codomain] *)
let when_one request face codomain =
  Term.Pi
    ( Signature_terms.irrelevant_binder "o",
      apply (bound request "ISONE") [ face ],
      codomain )

(* [Partial φ A] and [PartialP φ A] are [.(o : IsOne φ) → A] and
   [.(o : IsOne φ) → A o], as upstream [primPartial'] and [primPartialP']
   compute them. Both have type [{a : Level} (φ : I) (A : family) → SSet a]. *)
let define_partial request ~family ~body =
  start_declaration request;
  let signature =
    implicit "a" level
    @@ explicit "φ" (bound request "INTERVAL")
    @@ explicit "A" (family ())
    @@ strict_set (var 2)
  in
  declare request signature
    (Term.Function
       {
         tree = Some (Term.Bind (Term.Bind (Term.Bind (Term.Body (body ())))));
         constant = None;
         builtin = None;
       })

let partial request =
  define_partial request
    ~family:(fun () -> set (var 1))
    ~body:(fun () -> when_one request (var 1) (var 1))

let dependent_partial request =
  let proof = apply (Term.Def Term.erased) [ var 0 ] in
  define_partial request
    ~family:(fun () -> when_one request (var 0) (set (var 2)))
    ~body:(fun () -> when_one request (var 1) (apply (var 1) [ proof ]))

(* [Sub : {ℓ : Level} (A : Set ℓ) (φ : I) → Partial φ A → SSet ℓ] *)
let sub request =
  start_declaration request;
  let interval = bound request "INTERVAL" in
  let partial = bound request "PARTIAL" in
  declare request
    (implicit "ℓ" level
    @@ explicit "A" (set (var 0))
    @@ explicit "φ" interval
    @@ explicit "u" (apply partial [ var 2; var 0; var 1 ])
    @@ strict_set (var 3))
    Term.Axiom

(* The builtins that name a postulate. The simple ones are checked against
   upstream's types. *)

let postulate request =
  require_home request;
  Builtin_request.postulate request
    ~otherwise:(request.builtin ^ " needs a postulate")

let require_type (request : Builtin_request.t) id signature =
  if not (Builtin_request.has_type request id signature) then
    fail request (request.builtin ^ " does not have the type of the builtin")

let checked_postulate request signature =
  let id = postulate request in
  require_type request id (signature ());
  id

let empty_system request = record request (postulate request)

(* [itIsOne : IsOne i1] *)
let one_is_one request =
  let bound = bound request in
  record request
    (checked_postulate request (fun () ->
         apply (bound "ISONE") [ bound "IONE" ]))

(* [IsOne1 : (i j : I) → IsOne i → IsOne (primIMax i j)], and [IsOne2] from
   [IsOne j]. *)
let maximum_is_one request ~side =
  let bound = bound request in
  record request
    (checked_postulate request (fun () ->
         let is_one face = apply (bound "ISONE") [ face ] in
         explicit "i" (bound "INTERVAL")
         @@ explicit "j" (bound "INTERVAL")
         @@ arrow (is_one side)
         @@ is_one (apply (bound "primIMax") [ var 2; var 1 ])))

(* [inS : {ℓ : Level} {A : Set ℓ} {φ : I} (x : A) → Sub A φ (λ _ → x)] *)
let sub_in request =
  let bound = bound request in
  record request
    (checked_postulate request (fun () ->
         let constant =
           Term.Lam (Signature_terms.irrelevant_binder "_", var 1)
         in
         implicit "ℓ" level
         @@ implicit "A" (set (var 0))
         @@ implicit "φ" (bound "INTERVAL")
         @@ explicit "x" (var 1)
         @@ apply (bound "SUB") [ var 3; var 2; var 1; constant ]))

(* The hidden primitive of path application:
   [{ℓ : Level} {A : I → Set ℓ} {x : A i0} {y : A i1} → PathP A x y →
   (r : I) → A r]. *)
let add_path_application (request : Builtin_request.t) path =
  let e = request.state in
  let interval = bound request "INTERVAL" in
  let zero = bound request "IZERO" and one = bound request "IONE" in
  let type_ =
    implicit "ℓ" level
    @@ implicit "A" (arrow interval (set (var 1)))
    @@ implicit "x" (apply (var 0) [ zero ])
    @@ implicit "y" (apply (var 1) [ one ])
    @@ explicit "p" (apply (Term.Def path) [ var 3; var 2; var 1; var 0 ])
    @@ explicit "r" interval
    @@ apply (var 4) [ var 0 ]
  in
  Term.add_global e.core
    ~name:(Session.qualified e "PathP.apply")
    ~type_
    ~type_value:(Eval.eval e.core [] type_)
    (Term.Primitive Term.Path_apply)

(* [PathP : {a : Level} (A : I → Set a) → A i0 → A i1 → Set a] *)
let path (request : Builtin_request.t) =
  let e = request.state in
  let id =
    checked_postulate request (fun () ->
        let endpoint index side = apply (var index) [ bound request side ] in
        implicit "a" level
        @@ explicit "A" (arrow (bound request "INTERVAL") (set (var 1)))
        @@ arrow (endpoint 0 "IZERO")
        @@ arrow (endpoint 1 "IONE")
        @@ set (var 3))
  in
  record request id;
  (* As in Agda's builtinPathPHook, the family occurs strictly positively.
     Neither endpoint inherits that polarity. *)
  Session.Ids.replace e.session.occurrences id
    [| Session.Unused; Session.Strict_pos; Session.Mixed; Session.Mixed |];
  let path_elim = add_path_application request id in
  update_faces request (fun faces -> { faces with Term.path = id; path_elim });
  Session.happened e (Interface.Bound ("PATHAPPLY", path_elim))
