(* The types of the Kan and Glue operations and of the equivalence builtins,
   built from the operations bound so far. Open parts take the number of
   binders around them, so that one family or boundary can be used below
   further binders. *)

let var, binder, apply = Signature_terms.(var, binder, apply)
let set, level, join = Signature_terms.(set, level, join)
let explicit, implicit, arrow = Signature_terms.(explicit, implicit, arrow)
let successor level = apply (Term.Def Term.level_suc) [ level ]

let require_embedded (e : Session.state) token name owner =
  let verbatim source =
    String.equal e.qualifier owner
    && String.equal source (Source.bytes (Lex.source e.tokens))
  in
  match Library.find owner with
  | Some source when verbatim source -> ()
  | _ -> Session.fail e token (name ^ " is declared only by " ^ owner)

let builtin_id (e : Session.state) token name =
  match Interface.bound e.session.view name with
  | Some id -> id
  | None -> Session.fail e token ("missing builtin " ^ name)

let application e token name arguments =
  apply (Term.Def (builtin_id e token name)) arguments

(* Upstream's types of the Kan operations. Their declarations in
   Agda.Primitive.Cubical leave the type of an unused interval binder open;
   upstream solves it by comparing with these. Only that module can declare
   them. *)
let kan_type (e : Session.state) token name =
  let bound role =
    match Session.builtin e role with
    | Some id -> Term.Def id
    | None -> Session.fail e token ("primitive needs the " ^ role ^ " builtin")
  in
  let interval () = bound "INTERVAL" in
  let partial level face type_ =
    apply (bound "PARTIAL") [ level; face; type_ ]
  in
  let endpoint family side = apply family [ bound side ] in
  (* [{ℓ : I → Level} (A : (i : I) → Set (ℓ i)) → body] *)
  let over_line body =
    implicit "ℓ" (arrow (interval ()) level)
    @@ explicit "A" (explicit "i" (interval ()) (set (apply (var 1) [ var 0 ])))
    @@ body
  in
  let require_home () =
    if not (String.equal e.qualifier "Agda.Primitive.Cubical") then
      Session.fail e token (name ^ " is declared only by Agda.Primitive.Cubical")
  in
  match name with
  | "primHComp" ->
      (* [{ℓ} {A : Set ℓ} {φ : I} (u : (i : I) → Partial φ A) (a : A) → A] *)
      require_home ();
      Some
        (implicit "ℓ" level
        @@ implicit "A" (set (var 0))
        @@ implicit "φ" (interval ())
        @@ explicit "u"
             (explicit "i" (interval ()) (partial (var 3) (var 1) (var 2)))
        @@ explicit "a" (var 2) (var 3))
  | "primTransp" ->
      (* [{ℓ} (A) (φ : I) (a : A i0) → A i1] *)
      require_home ();
      Some
        (over_line
        @@ explicit "φ" (interval ())
        @@ explicit "a" (endpoint (var 1) "IZERO")
        @@ endpoint (var 2) "IONE")
  | "primComp" ->
      (* [{ℓ} (A) {φ : I} (u : (i : I) → Partial φ (A i)) (a : A i0) → A i1] *)
      require_home ();
      let wall =
        partial (apply (var 3) [ var 0 ]) (var 1) (apply (var 2) [ var 0 ])
      in
      Some
        (over_line
        @@ implicit "φ" (interval ())
        @@ explicit "u" (explicit "i" (interval ()) wall)
        @@ explicit "a" (endpoint (var 2) "IZERO")
        @@ endpoint (var 3) "IONE")
  | _ -> None

(* [prim^glueU] and [prim^unglueU] move between a composition of universes
   and its base:
   [{ℓ} {φ : I} {T : I → Partial φ (Set ℓ)} {A : Sub (Set ℓ) φ (T i0)}]. *)
let glue_universe_type e token ~introduction =
  let app = application e token in
  let interval = app "INTERVAL" [] in
  let universe_level = binder 0 and face = binder 1 in
  let family = binder 2 and base_extension = binder 3 in
  let universe depth = set (universe_level depth) in
  let next_level depth = successor (universe_level depth) in
  let family_at side depth = apply (family depth) [ app side [] ] in
  let boundary depth =
    [ next_level depth; universe depth; face depth; family_at "IZERO" depth ]
  in
  let base depth =
    app "primSubOut" (boundary depth @ [ base_extension depth ])
  in
  let composition depth =
    app "primHComp"
      [ next_level depth; universe depth; face depth; family depth; base depth ]
  in
  let wall = app "PARTIAL" [ next_level 3; face 3; universe 3 ] in
  let operation =
    if introduction then
      arrow
        (app "PARTIALP" [ universe_level 4; face 4; family_at "IONE" 4 ])
        (arrow (base 5) (composition 6))
    else arrow (composition 4) (base 5)
  in
  implicit "ℓ" level @@ implicit "φ" interval
  @@ implicit "T" (arrow interval wall)
  @@ implicit "A" (app "SUB" (boundary 3))
  @@ operation

(* The witness for transport is the fiber of moving a point along [E]. Keep
   the boundary in the Sub type and its projection identical:
   [{ℓ} (E : I → Set ℓ) (φ : I) (a : Partial φ (E i0))
    (b : Sub (E i1) φ (λ o → transport (a o))) → fiber]. *)
let transport_proof_type e token =
  let app = application e token in
  let interval = app "INTERVAL" [] in
  let zero = app "IZERO" [] and one = app "IONE" [] in
  let family_level = binder 0 and family = binder 1 in
  let face = binder 2 and partial_point = binder 3 in
  let extension = binder 4 in
  let family_at side depth = apply (family depth) [ side ] in
  let transport depth value =
    let constant_level =
      Term.Lam (Term.explicit "i", family_level (depth + 1))
    in
    app "primTransp" [ constant_level; family depth; zero; value ]
  in
  let boundary depth =
    let under = depth + 1 in
    let point =
      apply (partial_point under) [ Signature_terms.erased (var 0) ]
    in
    Term.Lam (Signature_terms.irrelevant_binder "o", transport under point)
  in
  let sub depth =
    [ family_level depth; family_at one depth; face depth; boundary depth ]
  in
  let fiber =
    let point = app "primSubOut" (sub 6 @ [ extension 6 ]) in
    let path =
      app "PATH" [ family_level 6; family_at one 6; transport 6 (var 0); point ]
    in
    app "SIGMA"
      [
        family_level 5;
        family_level 5;
        family_at zero 5;
        Term.Lam (Term.explicit "x", path);
      ]
  in
  implicit "ℓ" level
  @@ explicit "E" (explicit "i" interval (set (family_level 2)))
  @@ explicit "φ" interval
  @@ explicit "a" (app "PARTIAL" [ family_level 3; face 3; family_at zero 3 ])
  @@ explicit "b" (app "SUB" (sub 4))
  @@ fiber

(* Expected types for EQUIV, EQUIVFUN and EQUIVPROOF, in order of
   dependency. The first four parameters are the two levels and carriers.
   Only the forward map takes the carriers implicitly. *)
let equivalence_type (e : Session.state) token role =
  let app = application e token in
  let a = binder 0 and b = binder 1 in
  let source = binder 2 and target = binder 3 in
  let parameters depth = [ a depth; b depth; source depth; target depth ] in
  let join depth = join (a depth) (b depth) in
  let equivalence () = app "EQUIV" (parameters 4) in
  let forward_map equivalence depth =
    let forward = builtin_id e token "EQUIVFUN" in
    match Session.Ids.find_opt e.session.fields forward with
    | Some (_, 0) -> Term.Proj (equivalence, 0, forward)
    | _ -> app "EQUIVFUN" (parameters depth @ [ equivalence ])
  in
  (* [Σ A (λ x → w x ≡ y)], where [w] and [y] are binders 4 and 5. *)
  let fiber depth =
    let under = depth + 1 in
    let image = apply (forward_map (binder 4 under) under) [ var 0 ] in
    let path = app "PATH" [ b under; target under; image; binder 5 under ] in
    app "SIGMA"
      [ a depth; b depth; source depth; Term.Lam (Term.explicit "x", path) ]
  in
  let body =
    match role with
    | `Relation -> set (join 4)
    | `Forward ->
        explicit "w" (equivalence ()) @@ explicit "x" (source 5) (target 6)
    | `Proof ->
        explicit "w" (equivalence ())
        @@ explicit "y" (target 5)
        @@ explicit "i" (app "INTERVAL" [])
        @@ explicit "p" (app "PARTIAL" [ join 7; var 0; fiber 7 ])
        @@ app "SUB" [ join 8; fiber 8; var 1; var 0 ]
  in
  let carrier = match role with `Forward -> implicit | _ -> explicit in
  implicit "a" level @@ implicit "b" level
  @@ carrier "A" (set (a 2))
  @@ carrier "B" (set (b 3))
  @@ body

(* A raw first projection has its record's hidden parameters, not those
   of the forward map. Specialize them from the actual equivalence domain
   under fresh carriers, then compare the whole remaining function type. *)
let equivalence_projection (e : Session.state) id expected =
  let core = e.core in
  let specialize = List.fold_left (Session.instantiate_pi e) in
  let first_projection_of sigma =
    match Session.Ids.find_opt e.session.fields id with
    | Some (owner, 0) -> owner = sigma
    | _ -> false
  in
  match Interface.bound e.session.view "SIGMA" with
  | Some sigma when first_projection_of sigma -> (
      let carriers = List.init 4 (fun level -> Term.VRigid (level, [])) in
      let required = specialize (Eval.eval core [] expected) carriers in
      match Eval.force core required with
      | Term.VPi (_, domain, _) -> (
          match Eval.force core domain with
          | Term.VDef
              ( record,
                ([ Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _ ] as spine)
              )
            when record = sigma ->
              let actual =
                specialize (Term.global core id).Term.type_value
                  (Session.arguments_of_spine e spine)
              in
              Unify.convertible core 4 actual required
          | _ -> false)
      | _ -> false)
  | _ -> false

(* All three operations quantify the same levels, base, face, partial
   family and partial equivalence. Only formation takes explicit carriers.
   The map at each point goes from the partial family to the base. *)
let glue_type e token role =
  let app = application e token in
  let a = binder 0 and b = binder 1 and base = binder 2 in
  let face = binder 3 and family = binder 4 and equivalence = binder 5 in
  let side = app "PARTIAL" [ successor (b 4); face 4; set (b 4) ] in
  let equivalences =
    let fibre = apply (family 6) [ Signature_terms.erased (var 0) ] in
    let onto_base = app "EQUIV" [ b 6; a 6; fibre; base 6 ] in
    let over_face =
      Term.Lam (Signature_terms.irrelevant_binder "o", onto_base)
    in
    app "PARTIALP" [ join (b 5) (a 5); face 5; over_face ]
  in
  let glue depth =
    app "primGlue"
      [
        a depth;
        b depth;
        base depth;
        face depth;
        family depth;
        equivalence depth;
      ]
  in
  let result =
    match role with
    | `Formation -> set (b 6)
    | `Introduction ->
        explicit "t" (app "PARTIALP" [ b 6; face 6; family 6 ])
        @@ explicit "a" (base 7) (glue 8)
    | `Elimination -> explicit "x" (glue 6) (base 7)
  in
  let carrier = if role = `Formation then explicit else implicit in
  implicit "a" level @@ implicit "b" level
  @@ carrier "A" (set (a 2))
  @@ implicit "φ" (app "INTERVAL" [])
  @@ carrier "T" side @@ carrier "e" equivalences @@ result
