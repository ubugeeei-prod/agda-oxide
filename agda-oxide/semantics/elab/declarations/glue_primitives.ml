(* The Glue primitives. An embedded builtin module declares them verbatim;
   any other module must give them upstream's types, over an equivalence
   whose fields the evaluator can use. *)

let fail = Intrinsic_request.fail

(* The evaluator uses the equivalence's first projection and the centre
   and contraction of each fiber. Check those fields at fresh arguments,
   without relying on source names or assuming that contractibility is Σ.

   The fresh arguments are a b A B w y p, as rigid variables 0 to 6. *)
module Checked_equivalence = struct
  let malformed (request : Intrinsic_request.t) =
    Session.unsupported request.state request.token
      "primGlue needs a checked equivalence with contractible fibers"

  let require request condition = if not condition then malformed request
  let fresh level = Term.VRigid (level, [])
  let first_fresh count = List.init count fresh

  let require_equal (request : Intrinsic_request.t) depth actual expected =
    require request (Unify.convertible request.state.core depth actual expected)

  let call (request : Intrinsic_request.t) id arguments =
    let core = request.state.core in
    List.fold_left (Eval.apply core) (Eval.eval core [] (Term.Def id)) arguments

  (* The result type of a function at [argument]. *)
  let result_at (request : Intrinsic_request.t) type_ argument =
    let core = request.state.core in
    Term.tick core;
    match Eval.force core type_ with
    | Term.VPi (_, _, body) -> Eval.instantiate core body argument
    | _ -> malformed request

  (* The domain and codomain of an explicit relevant function. *)
  let explicit_function (request : Intrinsic_request.t) type_ =
    match Eval.force request.state.core type_ with
    | Term.VPi
        ( { visibility = Term.Explicit; erased = false; irrelevant = false; _ },
          domain,
          codomain ) ->
        (domain, codomain)
    | _ -> malformed request

  (* The record type of [self], which must have [count] usable fields, and
     the projection and type of each. *)
  let fields (request : Intrinsic_request.t) ~count type_ self =
    let e = request.state in
    let core = e.core in
    let is_argument = function Term.EApp _ -> true | _ -> false in
    let usable (info : Term.datatype) record spine =
      info.record && info.defined && info.indices = 0
      && (not (Session.Ids.mem e.session.coinductive record))
      && Array.length info.projections = count
      && List.length spine = info.parameters
      && List.for_all is_argument spine
    in
    match Eval.force core type_ with
    | Term.VDef (record, spine) -> (
        match Session.datatype_of e record with
        | Some info when usable info record spine ->
            let parameters = Session.arguments_of_spine e spine in
            let field index =
              let projection = info.projections.(index) in
              require request
                (not
                   (Term.irrelevant_field info index
                   || Session.Ids.mem e.session.erased projection));
              let signature = (Term.global core projection).Term.type_value in
              let specialized =
                List.fold_left (result_at request) signature parameters
              in
              (projection, result_at request specialized self)
            in
            (record, field)
        | _ -> malformed request)
    | _ -> malformed request

  let glue_names (request : Intrinsic_request.t) =
    let e = request.state in
    let core = e.core in
    let id = Cubical_signatures.builtin_id e request.token in
    let app = Cubical_signatures.application e request.token in
    let call = call request and require_equal = require_equal request in
    let fields = fields request in
    let extend = id "EQUIVPROOF" in
    let w = fresh 4 and y = fresh 5 and p = fresh 6 in
    (* w : Σ (A → B) isEquiv *)
    let sigma, component =
      fields ~count:2 (call (id "EQUIV") (first_fresh 4)) w
    in
    require request (sigma = id "SIGMA");
    let fst, map = component 0 and snd, witness = component 1 in
    let source, target = explicit_function request map in
    require_equal 5 source (fresh 2);
    require_equal 6 (Eval.instantiate core target y) (fresh 3);
    let equiv_fun = id "EQUIVFUN" in
    require_equal 5 (call equiv_fun (first_fresh 5)) (Eval.project core w 0 fst);
    (* The witness gives every y : B a contractible fiber. *)
    let _, evidence = fields ~count:1 witness (Eval.project core w 1 snd) in
    let proof, proof_type = evidence 0 in
    let point, contractible = explicit_function request proof_type in
    require_equal 5 point (fresh 3);
    let _, contraction =
      fields ~count:2 (Eval.instantiate core contractible y) p
    in
    let centre, fiber = contraction 0 and _, paths = contraction 1 in
    let expected_fiber =
      let var, apply = Signature_terms.(var, apply) in
      (* Below a b A B w y p, and x under the fiber's lambda. *)
      let image = apply (Term.Proj (var 3, 0, fst)) [ var 0 ] in
      let path = app "PATH" [ var 6; var 4; image; var 2 ] in
      app "SIGMA" [ var 6; var 5; var 4; Term.Lam (Term.explicit "x", path) ]
    in
    let environment =
      List.init 7 (fun index -> { Term.operand_raw = fresh (6 - index) })
    in
    require_equal 7 fiber (Eval.eval core environment expected_fiber);
    (* Every point of the fiber has a path from the centre. *)
    let other, path_type = explicit_function request paths in
    require_equal 7 other fiber;
    let level = call Term.level_max [ fresh 0; fresh 1 ] in
    require_equal 8
      (Eval.instantiate core path_type (fresh 7))
      (call (id "PATH") [ level; fiber; Eval.project core p 0 centre; fresh 7 ]);
    (* The endpoint transport rule uses this computation on a neutral
       equivalence. A witness with the right type alone need not reduce. *)
    let zero = call (id "IZERO") [] and partial = p in
    let extension = call extend (first_fresh 6 @ [ zero; partial ]) in
    let extended =
      call (id "primSubOut") [ level; fiber; zero; partial; extension ]
    in
    let contract =
      Eval.apply core (Eval.project core (Eval.project core w 1 snd) 0 proof) y
    in
    require_equal 7 extended (Eval.project core contract 0 centre);
    (* Only the endpoint equation was established. The uniform-face
       optimization additionally depends on the extension's open walls. *)
    { Term.equiv_fun; fst; snd; proof; centre; uniform_paths = None }
end

(* The names that the embedded Glue module fixes by its own text. *)
let embedded_glue_names (request : Intrinsic_request.t) =
  let e = request.state in
  let builtin_id = Intrinsic_request.builtin_id request in
  let sigma = Term.datatype_info e.core (builtin_id "SIGMA") in
  let proof =
    match Scope.find e.scope "isEquiv" with
    | Some { entity = Session.Global { id; _ }; _ } -> (
        match Session.datatype_of e id with
        | Some { Term.record = true; projections = [| proof |]; _ } -> proof
        | _ -> fail request "expected the isEquiv record")
    | _ -> fail request "missing isEquiv for primGlue"
  in
  match sigma.Term.projections with
  | [| fst; snd |] ->
      {
        Term.equiv_fun = builtin_id "EQUIVFUN";
        fst;
        snd;
        proof;
        centre = fst;
        uniform_paths = Some snd;
      }
  | _ -> fail request "primGlue needs the standard SIGMA shape"

let transport_names (request : Intrinsic_request.t) transport =
  match (Term.global request.state.core transport).Term.definition with
  | Term.Primitive (Term.Kan (Term.Transport, names)) -> names
  | _ -> fail request "expected the cubical transport primitive"

type role =
  | Glue_type
  | Glue
  | Unglue
  | Glue_universe
  | Unglue_universe
  | Face_forall

let owner = function
  | Glue_type | Glue | Unglue -> "Agda.Builtin.Cubical.Glue"
  | Glue_universe | Unglue_universe | Face_forall ->
      "Agda.Builtin.Cubical.HCompU"

let operation (request : Intrinsic_request.t) role ~embedded ~transport =
  let id = Cubical_signatures.builtin_id request.state request.token in
  match role with
  | Glue_type when embedded -> Term.Glue_type (embedded_glue_names request)
  | Glue_type -> Term.Glue_type (Checked_equivalence.glue_names request)
  | Glue -> Term.Glue (id "EQUIVFUN")
  | Unglue ->
      let equiv_fun = id "EQUIVFUN" in
      Term.Unglue { equiv_fun; glue = id "prim^glue" }
  | Glue_universe -> Term.Glue_universe transport
  | Unglue_universe ->
      Term.Unglue_universe { transport; glue = id "prim^glueU" }
  | Face_forall -> Term.Face_forall

let signature (request : Intrinsic_request.t) role =
  let e = request.state and token = request.token in
  match role with
  | Glue_type -> Cubical_signatures.glue_type e token `Formation
  | Glue -> Cubical_signatures.glue_type e token `Introduction
  | Unglue -> Cubical_signatures.glue_type e token `Elimination
  | Glue_universe ->
      Cubical_signatures.glue_universe_type e token ~introduction:true
  | Unglue_universe ->
      Cubical_signatures.glue_universe_type e token ~introduction:false
  | Face_forall ->
      let interval = Cubical_signatures.application e token "INTERVAL" [] in
      Signature_terms.(arrow (arrow interval interval) interval)

let require_free (request : Intrinsic_request.t) =
  let e = request.state in
  if Options.cubical e.options = `None then
    fail request (request.name ^ " requires cubical mode");
  if Interface.bound e.session.view request.name <> None then
    fail request ("duplicate binding for primitive " ^ request.name)

let install (request : Intrinsic_request.t) role =
  let e = request.state and token = request.token in
  let owner = owner role in
  let embedded = String.equal e.qualifier owner in
  if embedded then
    Cubical_signatures.require_embedded e token request.name owner
  else require_free request;
  let transport = Cubical_signatures.builtin_id e token "primTransp" in
  let names = transport_names request transport in
  let primitive =
    Term.Kan (operation request role ~embedded ~transport, names)
  in
  if embedded then Term.Primitive primitive
  else Intrinsic_request.install request (signature request role) primitive

let define (request : Intrinsic_request.t) =
  match request.name with
  | "primGlue" -> Some (install request Glue_type)
  | "prim^glue" -> Some (install request Glue)
  | "prim^unglue" -> Some (install request Unglue)
  | "prim^glueU" -> Some (install request Glue_universe)
  | "prim^unglueU" -> Some (install request Unglue_universe)
  | "primFaceForall" -> Some (install request Face_forall)
  | _ -> None
