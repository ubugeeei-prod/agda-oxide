(* A function bound to an arithmetic builtin computes on literals by the
   kernel's own arithmetic. That agrees with its clauses only if they define
   the same function, so the binding is refused unless the function has the
   builtin's type and satisfies its defining equations on open terms. The
   equations cover every constructor form and recurse structurally, so they
   determine the function on all numerals. *)
let verify_builtin e token kind id =
  let core = e.Session.core in
  let need name =
    match Session.builtin e name with
    | Some id -> id
    | None ->
        Session.fail e token
          ("this builtin needs the builtin " ^ name ^ " first")
  in
  let nat = need "NATURAL" in
  let zero = Eval.eval core [] (Term.Con (need "ZERO")) in
  let suc value =
    Eval.apply core (Eval.eval core [] (Term.Con (need "SUC"))) value
  in
  let call id arguments =
    List.fold_left (Eval.apply core) (Eval.eval core [] (Term.Def id)) arguments
  in
  let f left right = call id [ left; right ] in
  let m = Term.VRigid (0, []) and n = Term.VRigid (1, []) in
  let same = Unify.convertible core 2 in
  (* The equations are built only once the type is known to fit: applying a
     function of another type to two arguments need not make sense. *)
  let check result satisfies_equations =
    let type_ =
      Term.Pi
        ( Term.explicit "_",
          Term.Def nat,
          Term.Pi (Term.explicit "_", Term.Def nat, Term.Def result) )
    in
    if
      not
        (Unify.convertible core 0 (Term.global core id).Term.type_value
           (Eval.eval core [] type_))
    then
      Session.fail e token "this function does not have the type of the builtin";
    if not (satisfies_equations ()) then
      Session.fail e token
        "this function does not satisfy the defining equations of the builtin"
  in
  let boolean name = Eval.eval core [] (Term.Con (need name)) in
  match kind with
  | Term.Nat_plus ->
      check nat (fun () ->
          (same (f zero n) n && same (f (suc m) n) (suc (f m n)))
          || (same (f m zero) m && same (f m (suc n)) (suc (f m n))))
  | Term.Nat_minus ->
      check nat (fun () ->
          (* If the second argument is blocked by matching on the first,
             checking the two constructor forms establishes the same base. *)
          (same (f n zero) n
          || (same (f zero zero) zero && same (f (suc n) zero) (suc n)))
          && same (f zero (suc m)) zero
          && same (f (suc n) (suc m)) (f n m))
  | Term.Nat_times ->
      let plus = need "NATPLUS" in
      let step result summand smaller =
        same result (call plus [ summand; smaller ])
        || same result (call plus [ smaller; summand ])
      in
      check nat (fun () ->
          (same (f zero n) zero && step (f (suc m) n) n (f m n))
          || (same (f m zero) zero && step (f m (suc n)) m (f m n)))
  | Term.Nat_equal ->
      let true_ = boolean "TRUE" and false_ = boolean "FALSE" in
      check (need "BOOL") (fun () ->
          same (f zero zero) true_
          && same (f zero (suc n)) false_
          && same (f (suc m) zero) false_
          && same (f (suc m) (suc n)) (f m n))
  | Term.Nat_less ->
      let true_ = boolean "TRUE" and false_ = boolean "FALSE" in
      check (need "BOOL") (fun () ->
          same (f zero zero) false_
          && same (f (suc m) zero) false_
          && same (f zero (suc n)) true_
          && same (f (suc m) (suc n)) (f m n))
  | Term.Nat_div_helper | Term.Nat_mod_helper ->
      (* On four literals the kernel divides instead of running the clauses. *)
      let k = Term.VRigid (0, []) and m = Term.VRigid (1, []) in
      let n = Term.VRigid (2, []) and j = Term.VRigid (3, []) in
      let g k m n j = call id [ k; m; n; j ] in
      let arrow codomain =
        Term.Pi (Term.explicit "_", Term.Def nat, codomain)
      in
      if
        not
          (Unify.convertible core 0 (Term.global core id).Term.type_value
             (Eval.eval core [] (arrow (arrow (arrow (arrow (Term.Def nat)))))))
      then
        Session.fail e token
          "this function does not have the type of the builtin";
      let equations =
        if kind = Term.Nat_div_helper then
          [
            (g k m zero j, k);
            (g k m (suc n) zero, g (suc k) m n m);
            (g k m (suc n) (suc j), g k m n j);
          ]
        else
          [
            (g k m zero j, k);
            (g k m (suc n) zero, g zero m n m);
            (g k m (suc n) (suc j), g (suc k) m n j);
          ]
      in
      List.iter
        (fun (left, right) ->
          if not (Unify.convertible core 4 left right) then
            Session.fail e token
              "this function does not satisfy the defining equations of the \
               builtin")
        equations

let primitive_identity e token name =
  match (Session.builtin e "EQUALITY", Session.standard_equality e) with
  | None, _ -> Session.fail e token (name ^ " needs the EQUALITY builtin")
  | Some _, None ->
      Session.fail e token (name ^ " needs the standard equality type")
  | Some _, Some identity -> identity

(* Primitive declarations install kernel operations only after checking their
   complete dependent types. *)
let strict_primitive e token name type_ =
  let core = e.Session.core in
  let level = Term.Def Term.level_type in
  let set index = Term.Sort (Term.Universe (Term.Var index)) in
  let hidden name domain body =
    Term.Pi
      ( { (Term.explicit name) with Term.visibility = Term.Implicit },
        domain,
        body )
  in
  let explicit_pi name domain body =
    Term.Pi (Term.explicit name, domain, body)
  in
  let apply fn arguments =
    List.fold_left (fun fn argument -> Term.App (fn, argument)) fn arguments
  in
  let has_type actual expected =
    Unify.convertible core 0 actual (Eval.eval core [] expected)
  in
  let dependent_function result =
    hidden "a" level
      (hidden "b" level
         (hidden "A" (set 1)
            (hidden "B"
               (explicit_pi "y" (Term.Var 0) (set 2))
               (explicit_pi "x" (Term.Var 1)
                  (explicit_pi "f"
                     (explicit_pi "y" (Term.Var 2)
                        (Term.App (Term.Var 2, Term.Var 0)))
                     result)))))
  in
  let result = Term.App (Term.Var 2, Term.Var 1) in
  let strict, expected =
    match name with
    | "primForce" -> (Term.Force, dependent_function result)
    | "primForceLemma" ->
        let force =
          match Scope.find e.scope "primForce" with
          | Some
              {
                entity =
                  Session.Global
                    { id; prefix = 0; parameters = 0; reexported = false };
                _;
              }
            when (Term.global core id).Term.definition
                 = Term.Primitive (Term.Strict Term.Force) ->
              Term.Def id
          | _ -> Session.fail e token "primForceLemma needs primForce in scope"
        in
        let equality, refl = primitive_identity e token name in
        let lhs =
          apply force
            [
              Term.Var 5;
              Term.Var 4;
              Term.Var 3;
              Term.Var 2;
              Term.Var 1;
              Term.Var 0;
            ]
        in
        let rhs = Term.App (Term.Var 0, Term.Var 1) in
        ( Term.Force_lemma refl,
          dependent_function
            (apply (Term.Def equality) [ Term.Var 4; result; lhs; rhs ]) )
    | _ -> Session.unsupported e token ("primitive " ^ name)
  in
  if not (has_type type_ expected) then
    Session.fail e token (name ^ " does not have the type of the primitive");
  Term.Primitive (Term.Strict strict)

(* Signatures of floating-point and reflection primitives, including the
   ones which stay neutral during evaluation. *)
let builtin_signature e token name =
  let known name =
    match Session.builtin e name with
    | Some id -> Term.Def id
    | None -> Session.fail e token ("primitive needs the " ^ name ^ " builtin")
  in
  let arrow domain codomain = Term.Pi (Term.explicit "", domain, codomain) in
  let zero = Term.Def Term.level_zero in
  let maybe item = Term.App (Term.App (known "MAYBE", zero), item) in
  let pair first second =
    Term.App
      ( Term.App (Term.App (Term.App (known "SIGMA", zero), zero), first),
        Term.Lam (Term.explicit "_", second) )
  in
  let integer () = known "INTEGER" in
  let float_function name =
    let float = known "FLOAT" in
    let unary result = arrow float result
    and binary result = arrow float (arrow float result) in
    match name with
    | "primFloatInequality" | "primFloatEquality" | "primFloatLess" ->
        Some (binary (known "BOOL"))
    | "primFloatIsInfinite" | "primFloatIsNaN" | "primFloatIsNegativeZero"
    | "primFloatIsSafeInteger" ->
        Some (unary (known "BOOL"))
    | "primFloatToWord64" -> Some (unary (maybe (known "WORD64")))
    | "primNatToFloat" -> Some (arrow (known "NATURAL") float)
    | "primIntToFloat" -> Some (arrow (integer ()) float)
    | "primFloatRound" | "primFloatFloor" | "primFloatCeiling" ->
        Some (unary (maybe (integer ())))
    | "primFloatToRatio" -> Some (unary (pair (integer ()) (integer ())))
    | "primRatioToFloat" -> Some (arrow (integer ()) (arrow (integer ()) float))
    | "primFloatDecode" -> Some (unary (maybe (pair (integer ()) (integer ()))))
    | "primFloatEncode" ->
        Some (arrow (integer ()) (arrow (integer ()) (maybe float)))
    | "primShowFloat" -> Some (unary (known "STRING"))
    | "primFloatPlus" | "primFloatMinus" | "primFloatTimes" | "primFloatDiv"
    | "primFloatPow" | "primFloatATan2" ->
        Some (binary float)
    | _ -> Some (unary float)
  in
  match name with
  | "primFloatInequality" | "primFloatEquality" | "primFloatLess"
  | "primFloatIsInfinite" | "primFloatIsNaN" | "primFloatIsNegativeZero"
  | "primFloatIsSafeInteger" | "primFloatToWord64" | "primNatToFloat"
  | "primIntToFloat" | "primFloatRound" | "primFloatFloor" | "primFloatCeiling"
  | "primFloatToRatio" | "primRatioToFloat" | "primFloatDecode"
  | "primFloatEncode" | "primShowFloat" | "primFloatPlus" | "primFloatMinus"
  | "primFloatTimes" | "primFloatDiv" | "primFloatPow" | "primFloatATan2"
  | "primFloatNegate" | "primFloatSqrt" | "primFloatExp" | "primFloatLog"
  | "primFloatSin" | "primFloatCos" | "primFloatTan" | "primFloatASin"
  | "primFloatACos" | "primFloatATan" | "primFloatSinh" | "primFloatCosh"
  | "primFloatTanh" | "primFloatASinh" | "primFloatACosh" | "primFloatATanh" ->
      float_function name
  | "primQNameFixity" -> Some (arrow (known "QNAME") (known "FIXITY"))
  | "primQNameToWord64s" ->
      Some (arrow (known "QNAME") (pair (known "WORD64") (known "WORD64")))
  | "primMetaEquality" | "primMetaLess" ->
      let meta = known "AGDAMETA" in
      Some (arrow meta (arrow meta (known "BOOL")))
  | "primShowMeta" -> Some (arrow (known "AGDAMETA") (known "STRING"))
  | "primMetaToNat" -> Some (arrow (known "AGDAMETA") (known "NATURAL"))
  | _ -> None

(* Upstream's types of the Kan operations. Their declarations in
   Agda.Primitive.Cubical leave the type of an unused interval binder open;
   upstream solves it by comparing with these. Only that module can declare
   them. *)
let kan_type e token name =
  let kan = name = "primHComp" || name = "primTransp" || name = "primComp" in
  if kan && not (String.equal e.Session.qualifier "Agda.Primitive.Cubical") then
    Session.fail e token (name ^ " is declared only by Agda.Primitive.Cubical");
  let known name =
    match Session.builtin e name with
    | Some id -> Term.Def id
    | None -> Session.fail e token ("primitive needs the " ^ name ^ " builtin")
  in
  let pi visibility name domain body =
    Term.Pi ({ (Term.explicit name) with Term.visibility }, domain, body)
  in
  let explicit = pi Term.Explicit and implicit = pi Term.Implicit in
  let interval () = known "INTERVAL" in
  let partial level face type_ =
    Term.App (Term.App (Term.App (known "PARTIAL", level), face), type_)
  in
  let family () =
    (* ℓ : I → Level and A : (i : I) → Set (ℓ i). *)
    explicit "A"
      (explicit "i" (interval ())
         (Term.Sort (Term.Universe (Term.App (Term.Var 1, Term.Var 0)))))
  in
  match name with
  | "primHComp" ->
      Some
        (implicit "ℓ" (Term.Def Term.level_type)
           (implicit "A" (Term.Sort (Term.Universe (Term.Var 0)))
              (implicit "φ" (interval ())
                 (explicit "u"
                    (explicit "i" (interval ())
                       (partial (Term.Var 3) (Term.Var 1) (Term.Var 2)))
                    (explicit "a" (Term.Var 2) (Term.Var 3))))))
  | "primTransp" ->
      Some
        (implicit "ℓ"
           (explicit "_" (interval ()) (Term.Def Term.level_type))
           (family ()
              (explicit "φ" (interval ())
                 (explicit "a"
                    (Term.App (Term.Var 1, known "IZERO"))
                    (Term.App (Term.Var 2, known "IONE"))))))
  | "primComp" ->
      Some
        (implicit "ℓ"
           (explicit "_" (interval ()) (Term.Def Term.level_type))
           (family ()
              (implicit "φ" (interval ())
                 (explicit "u"
                    (explicit "i" (interval ())
                       (partial
                          (Term.App (Term.Var 3, Term.Var 0))
                          (Term.Var 1)
                          (Term.App (Term.Var 2, Term.Var 0))))
                    (explicit "a"
                       (Term.App (Term.Var 2, known "IZERO"))
                       (Term.App (Term.Var 3, known "IONE")))))))
  | _ -> None

let require_embedded e token name module_name =
  match Library.find module_name with
  | Some source
    when String.equal e.Session.qualifier module_name
         && String.equal source (Source.bytes (Lex.source e.tokens)) ->
      ()
  | _ -> Session.fail e token (name ^ " is declared only by " ^ module_name)

(* Build the closed types from the bound operations. The context depths in
   these telescopes count from the level parameter, so that the same family
   and boundary can be used under additional binders. *)
let cubical_id (e : Session.state) token name =
  match Interface.bound e.session.view name with
  | Some id -> id
  | None -> Session.fail e token ("missing builtin " ^ name)

let cubical_application e token name arguments =
  let id = cubical_id e token name in
  List.fold_left (fun head arg -> Term.App (head, arg)) (Term.Def id) arguments

let glue_universe_type e token ~introduction =
  let app = cubical_application e token in
  let interval = app "INTERVAL" [] in
  let hidden name ty rest =
    Term.Pi
      ({ (Term.explicit name) with Term.visibility = Term.Implicit }, ty, rest)
  in
  let arrow domain result = Term.Pi (Term.explicit "", domain, result) in
  (* {ℓ} {φ} {T} {A} *)
  let level depth = Term.Var (depth - 1) in
  let set depth = Term.Sort (Term.Universe (level depth)) in
  let successor depth = Term.App (Term.Def Term.level_suc, level depth) in
  let face depth = Term.Var (depth - 2) in
  let family depth = Term.Var (depth - 3) in
  let wall = arrow interval (app "PARTIAL" [ successor 3; face 3; set 3 ]) in
  let sub depth =
    [
      successor depth;
      set depth;
      face depth;
      Term.App (family depth, app "IZERO" []);
    ]
  in
  let base depth = app "primSubOut" (sub depth @ [ Term.Var (depth - 4) ]) in
  let composition depth =
    app "primHComp"
      [ successor depth; set depth; face depth; family depth; base depth ]
  in
  let result =
    if introduction then
      arrow
        (app "PARTIALP" [ level 4; face 4; Term.App (family 4, app "IONE" []) ])
        (arrow (base 5) (composition 6))
    else arrow (composition 4) (base 5)
  in
  hidden "ℓ" (Term.Def Term.level_type)
    (hidden "φ" interval
       (hidden "T" wall (hidden "A" (app "SUB" (sub 3)) result)))

(* The witness for transport is the fiber of moving a point along E.
   Keep the boundary in the Sub type and its projection identical. *)
let transport_proof_type e token =
  let app = cubical_application e token in
  let interval = app "INTERVAL" [] in
  let explicit name ty rest = Term.Pi (Term.explicit name, ty, rest) in
  let zero = app "IZERO" [] and one = app "IONE" [] in
  (* {ℓ} E φ a b *)
  let level d = Term.Var (d - 1) and family d = Term.Var (d - 2) in
  let face d = Term.Var (d - 3) in
  let at d i = Term.App (family d, i) in
  let transport d value =
    app "primTransp"
      [ Term.Lam (Term.explicit "i", level (d + 1)); family d; zero; value ]
  in
  let boundary d =
    let proof = { (Term.explicit "o") with Term.irrelevant = true } in
    Term.Lam
      ( proof,
        transport (d + 1)
          (Term.App
             (Term.Var (d - 3), Term.App (Term.Def Term.erased, Term.Var 0))) )
  in
  let sub d = [ level d; at d one; face d; boundary d ] in
  let point = app "primSubOut" (sub 6 @ [ Term.Var 1 ]) in
  let path =
    app "PATH" [ level 6; at 6 one; transport 6 (Term.Var 0); point ]
  in
  let result =
    app "SIGMA"
      [ level 5; level 5; at 5 zero; Term.Lam (Term.explicit "x", path) ]
  in
  Term.Pi
    ( { (Term.explicit "ℓ") with Term.visibility = Term.Implicit },
      Term.Def Term.level_type,
      explicit "E"
        (explicit "i" interval (Term.Sort (Term.Universe (level 2))))
        (explicit "φ" interval
           (explicit "a"
              (app "PARTIAL" [ level 3; face 3; at 3 zero ])
              (explicit "b" (app "SUB" (sub 4)) result))) )

(* Expected types for EQUIV, EQUIVFUN and EQUIVPROOF, in order of
   dependency. The first four parameters are the two levels and carriers.
   Only the forward map takes the carriers implicitly. *)
let equivalence_type e token role =
  let app = cubical_application e token in
  let explicit name domain rest = Term.Pi (Term.explicit name, domain, rest) in
  let hidden name domain rest =
    Term.Pi
      ( { (Term.explicit name) with Term.visibility = Term.Implicit },
        domain,
        rest )
  in
  let level = Term.Def Term.level_type in
  let set l = Term.Sort (Term.Universe l) in
  let a d = Term.Var (d - 1) and b d = Term.Var (d - 2) in
  let src d = Term.Var (d - 3) and dst d = Term.Var (d - 4) in
  let join d = Term.App (Term.App (Term.Def Term.level_max, a d), b d) in
  let args d = [ a d; b d; src d; dst d ] in
  let equiv () = app "EQUIV" (args 4) in
  let body =
    match role with
    | `Relation -> set (join 4)
    | `Forward -> explicit "w" (equiv ()) (explicit "x" (src 5) (dst 6))
    | `Proof ->
        let forward = cubical_id e token "EQUIVFUN" in
        (* w y i p, then a fresh x under the fiber's lambda. *)
        let fiber depth =
          let d = depth + 1 in
          let w = Term.Var (d - 5) and y = Term.Var (d - 6) in
          let fn =
            match Session.Ids.find_opt e.session.fields forward with
            | Some (_, 0) -> Term.Proj (w, 0, forward)
            | _ -> app "EQUIVFUN" (args d @ [ w ])
          in
          let path = app "PATH" [ b d; dst d; Term.App (fn, Term.Var 0); y ] in
          app "SIGMA"
            [ a depth; b depth; src depth; Term.Lam (Term.explicit "x", path) ]
        in
        let partial = app "PARTIAL" [ join 7; Term.Var 0; fiber 7 ] in
        let extension = app "SUB" [ join 8; fiber 8; Term.Var 1; Term.Var 0 ] in
        explicit "w" (equiv ())
          (explicit "y" (dst 5)
             (explicit "i" (app "INTERVAL" []) (explicit "p" partial extension)))
  in
  let carrier = match role with `Forward -> hidden | _ -> explicit in
  hidden "a" level
    (hidden "b" level (carrier "A" (set (a 2)) (carrier "B" (set (b 3)) body)))

(* A raw first projection has its record's hidden parameters, not those
   of the forward map. Specialize them from the actual equivalence domain
   under fresh carriers, then compare the whole remaining function type. *)
let equivalence_projection (e : Session.state) id expected =
  match
    ( Session.Ids.find_opt e.session.fields id,
      Interface.bound e.session.view "SIGMA" )
  with
  | Some (owner, 0), Some sigma when owner = sigma -> (
      let arguments = List.init 4 (fun i -> Term.VRigid (i, [])) in
      let required =
        List.fold_left (Session.instantiate_pi e)
          (Eval.eval e.core [] expected)
          arguments
      in
      match Eval.force e.core required with
      | Term.VPi (_, domain, _) -> (
          match Eval.force e.core domain with
          | Term.VDef
              ( record,
                ([ Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _ ] as spine)
              )
            when record = sigma ->
              let actual =
                List.fold_left (Session.instantiate_pi e)
                  (Term.global e.core id).Term.type_value
                  (Session.arguments_of_spine e spine)
              in
              Unify.convertible e.core 4 actual required
          | _ -> false)
      | _ -> false)
  | _ -> false

(* All three operations quantify the same levels, base, face, partial
   family and partial equivalence. Only formation takes explicit carriers.
   The map at each point goes from the partial family to the base. *)
let glue_type e token role =
  let app = cubical_application e token in
  let level = Term.Def Term.level_type in
  let set l = Term.Sort (Term.Universe l) in
  let explicit name ty body = Term.Pi (Term.explicit name, ty, body) in
  let hidden name ty body =
    Term.Pi
      ({ (Term.explicit name) with Term.visibility = Term.Implicit }, ty, body)
  in
  let binder = if role = `Formation then explicit else hidden in
  let a d = Term.Var (d - 1) and b d = Term.Var (d - 2) in
  let base d = Term.Var (d - 3) and face d = Term.Var (d - 4) in
  let family d = Term.Var (d - 5) and equiv d = Term.Var (d - 6) in
  let side =
    app "PARTIAL" [ Term.App (Term.Def Term.level_suc, b 4); face 4; set (b 4) ]
  in
  let image =
    let proof = { (Term.explicit "o") with Term.irrelevant = true } in
    let at = Term.App (family 6, Term.App (Term.Def Term.erased, Term.Var 0)) in
    let join = Term.App (Term.App (Term.Def Term.level_max, b 5), a 5) in
    let rel = app "EQUIV" [ b 6; a 6; at; base 6 ] in
    app "PARTIALP" [ join; face 5; Term.Lam (proof, rel) ]
  in
  let glue d = app "primGlue" [ a d; b d; base d; face d; family d; equiv d ] in
  let result =
    match role with
    | `Formation -> set (b 6)
    | `Introduction ->
        explicit "t"
          (app "PARTIALP" [ b 6; face 6; family 6 ])
          (explicit "a" (base 7) (glue 8))
    | `Elimination -> explicit "x" (glue 6) (base 7)
  in
  hidden "a" level
    (hidden "b" level
       (binder "A"
          (set (a 2))
          (hidden "φ" (app "INTERVAL" [])
             (binder "T" side (binder "e" image result)))))
