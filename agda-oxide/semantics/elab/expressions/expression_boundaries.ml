(* The equations that terms of cubical type theory owe at their endpoints and
   on their faces: the ends of a path, and the sides of a Kan operation. *)

(* A path lambda's body, under its interval variable, must be [x] at [i0]
   and [y] at [i1]. *)
let path_boundary e ctx token family body x y =
  List.iter
    (fun (name, expected) ->
      let endpoint =
        match Session.builtin e name with
        | Some id -> Term.VDef (id, [])
        | None -> Session.fail e token ("a path needs the " ^ name ^ " builtin")
      in
      let actual =
        Eval.eval e.Session.core
          ({ Term.operand_raw = endpoint } :: ctx.Context.env)
          body
      in
      Term.set_origin e.core token;
      try
        match
          Unify.undo_on_error e.core (fun () ->
              Unify.equate e.core ctx.level actual expected)
        with
        | () -> ()
        | exception Term.Mismatch ->
            (* A partial argument can have empty extent at this endpoint.
               Compare checked applications at the endpoint type so each
               argument is tested only on its own face. *)
            Unify.equate_argument e.core
              ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
              ctx.level
              (Eval.apply e.core family endpoint)
              actual expected [@nontail]
      with Term.Mismatch ->
        Session.fail e token
          (Printf.sprintf "%s != %s of type %s"
             (Session.show e ctx actual)
             (Session.show e ctx expected)
             (Session.show e ctx (Eval.apply e.core family endpoint))))
    [ ("IZERO", x); ("IONE", y) ]

(* {1 Faces} *)

let endpoint endpoints positive =
  Term.VDef ((if positive then endpoints.Term.one else endpoints.zero), [])

(* A constructor pattern may refine an earlier slot with a term
   containing a later interval coordinate. Refresh from the first
   such definition so dependent sibling fields see the endpoint. *)
let refine_face (e : Session.state) (ctx : Session.ctx) slot value =
  let rec earliest lower level = function
    | [] -> lower
    | item :: rest ->
        let item = Eval.force_operand e.core item in
        Term.tick e.core;
        let lower =
          match item with
          | Term.VRigid (i, []) when i <> slot -> lower
          | Term.VDef (_, []) | Term.VCon (_, []) | Term.VLit _ -> lower
          | _ when level < lower && Session.mentions e ctx slot item -> level
          | _ -> lower
        in
        earliest lower (level - 1) rest
  in
  let flexible = earliest slot (ctx.Context.level - 1) ctx.env in
  Session.refine e ctx ~flexible slot value

(* Upstream's [forallFaceMaps]: each conjunction of the formula's normal
   form gives the endpoints of its variables, and the context where they
   hold. Contradictory conjunctions give none. Other atoms are ignored when
   no metavariable blocks them, which only strengthens a check. *)
let face_contexts e ctx token endpoints face =
  let core = e.Session.core in
  (* The sides can be a postponed system. Its expected type now fixes
     the leading binder and checking its clauses determines the face. *)
  let formula = Session.eval e ctx face in
  (match Eval.force core formula with
  | (Term.VFlex _ | Term.VBlocked _) when e.constructor_obligations <> [] ->
      Metas.settle e;
      ignore (Metas.settle_constructors e)
  | _ -> ());
  let inspect atom =
    match Eval.force core atom with
    | Term.VFlex _ | Term.VBlocked _ ->
        Session.unsupported e token
          (Session.text e token ^ ": a formula that waits for a metavariable")
    | atom -> atom
  in
  List.filter_map
    (fun clause -> Unify.face_assignment core inspect clause)
    (Unify.interval_form core formula)
  |> List.map
       (List.fold_left
          (fun ctx (slot, positive) ->
            refine_face e ctx slot (endpoint endpoints positive))
          ctx)

(* {1 Kan operations} *)

(* A partial union must agree on the intersection even if reduction
   would select one of the sides at once. Compare the two checked terms
   before applying any further arguments to their result. *)
let union_boundary e ctx token endpoints i j left right =
  let core = e.Session.core in
  let both = Term.App (Term.App (Term.Def endpoints.Term.min, i), j) in
  List.iter
    (fun restricted ->
      let at term =
        Eval.apply core
          (Session.eval e restricted term)
          (Term.VDef (Term.erased, []))
      in
      let lhs = at left and rhs = at right in
      Term.set_origin core token;
      try Unify.equate core ctx.Context.level lhs rhs
      with Term.Mismatch ->
        Session.fail e token
          (Printf.sprintf "%s !=< %s on the overlap"
             (Session.show e restricted lhs)
             (Session.show e restricted rhs)))
    (face_contexts e ctx token endpoints both)

let glue_boundary e ctx token (names : Term.kan_names) face side base image =
  List.iter
    (fun restricted ->
      let at term = Eval.eval e.Session.core restricted.Context.env term in
      let value = Eval.apply e.core (at side) (Term.VDef (Term.erased, [])) in
      let back = image at value in
      let base = at base in
      Term.set_origin e.core token;
      try Unify.equate e.core ctx.Context.level base back
      with Term.Mismatch ->
        Session.fail e token
          (Printf.sprintf "%s != %s on the glue face"
             (Session.show e restricted base)
             (Session.show e restricted back)))
    (face_contexts e ctx token names.Term.endpoints face)

let transport_side_condition e ctx token (names : Term.kan_names) level family
    face =
  let core = e.Session.core in
  List.iter
    (fun restricted ->
      let line = Eval.eval core restricted.Context.env family in
      let fresh = Term.VRigid (ctx.Context.level, []) in
      let left = Eval.apply core line fresh in
      let right = Eval.apply core line (endpoint names.Term.endpoints false) in
      Term.set_origin core token;
      try Unify.equate core (ctx.level + 1) left right
      with Term.Mismatch ->
        let inner =
          Session.bind e restricted "i" (Term.explicit "i")
            (Session.interval_type e token)
        in
        let sort =
          Term.VSort
            (Term.VUniverse
               (Eval.apply core (Eval.eval core restricted.env level) fresh))
        in
        Session.fail e token
          (Printf.sprintf "%s != %s of type %s"
             (Session.show e inner left)
             (Session.show e inner right)
             (Session.show e inner sort)))
    (face_contexts e ctx token names.Term.endpoints face)

(* Upstream's [checkPrimHComp]: [u i0] equals [λ _ → a] as a partial element
   of [Partial φ A], that is, wherever [φ] holds. *)
let composition_base_condition e ctx token (names : Term.kan_names) type_ face
    sides base =
  let core = e.Session.core in
  List.iter
    (fun restricted ->
      let at term = Eval.eval core restricted.Context.env term in
      let side =
        Eval.apply core
          (Eval.apply core (at sides) (endpoint names.Term.endpoints false))
          (Term.VDef (Term.erased, []))
      in
      let base = at base in
      Term.set_origin core token;
      try Unify.equate core ctx.Context.level base side
      with Term.Mismatch ->
        Session.fail e token
          (Printf.sprintf "%s != %s of type %s"
             (Session.show e restricted base)
             (Session.show e restricted side)
             (Session.show e restricted (at type_))))
    (face_contexts e ctx token names.Term.endpoints face)

(* Upstream's [checkPrimTrans]. [primTransp {ℓ} A φ] must be applied at
   least to its line and formula, and the line must be constant where [φ]
   holds: under each assignment of endpoints that makes [φ] [i1], [A] equals
   [λ _ → A i0]. Every application of a Kan operation that the elaborator
   builds from source passes here. *)
let check_primitive e ctx token primitive arguments =
  match (primitive, arguments) with
  | Term.Partial_union endpoints, _ :: i :: j :: _ :: left :: right :: _ ->
      union_boundary e ctx token endpoints i j left right
  | ( Term.Kan (Term.Glue equiv_fun, names),
      la :: lt :: type_ :: face :: family :: equiv :: side :: base :: _ ) ->
      glue_boundary e ctx token names face side base (fun at value ->
          Eval.glue_image e.Session.core equiv_fun (at la) (at lt) (at type_)
            (at family) (at equiv) value)
  | ( Term.Kan (Term.Glue_universe transport, names),
      level :: face :: family :: _ :: side :: base :: _ ) ->
      glue_boundary e ctx token names face side base (fun at value ->
          Eval.transport_back e.Session.core names transport (at level)
            (at family) value)
  | Term.Kan (Term.Transport, names), level :: family :: face :: _ ->
      transport_side_condition e ctx token names level family face
  | ( Term.Kan (Term.Homogeneous_composition, names),
      _ :: type_ :: face :: sides :: base :: _ ) ->
      composition_base_condition e ctx token names type_ face sides base
  | ( Term.Kan (Term.Composition _, names),
      _ :: family :: face :: sides :: base :: _ ) ->
      (* Upstream's [checkPrimComp]: the same condition at [A i0]. *)
      let type_ = Term.App (family, Term.Def names.Term.endpoints.zero) in
      composition_base_condition e ctx token names type_ face sides base
  | ( ( Term.Partial_union _
      | Term.Kan
          ( ( Term.Glue _ | Term.Glue_universe _ | Term.Transport
            | Term.Homogeneous_composition | Term.Composition _ ),
            _ ) ),
      _ ) ->
      Session.fail e token (Session.text e token ^ " must be fully applied")
  | _ -> ()

let check_kan_application e ctx token term =
  let rec spine term arguments =
    match term with
    | Term.App (fn, argument) -> spine fn (argument :: arguments)
    | head -> (head, arguments)
  in
  match spine term [] with
  | Term.Def id, arguments -> (
      match (Term.global e.Session.core id).Term.definition with
      | Term.Primitive primitive ->
          check_primitive e ctx token primitive arguments
      | _ -> ())
  | _ -> ()
