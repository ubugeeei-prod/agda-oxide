(* A path lambda's body, under its interval variable, must be [x] at [i0]
   and [y] at [i1]. *)
let rec path_boundary e ctx token family body x y =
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

(* Upstream's [checkPrimTrans]. [primTransp {ℓ} A φ] must be applied at
   least to its line and formula, and the line must be constant where [φ]
   holds: under each assignment of endpoints that makes [φ] [i1], [A] equals
   [λ _ → A i0]. Every application of a Kan operation that the elaborator
   builds from source passes here. *)
and check_kan_application e ctx token term =
  let rec spine term arguments =
    match term with
    | Term.App (fn, argument) -> spine fn (argument :: arguments)
    | head -> (head, arguments)
  in
  match spine term [] with
  | Term.Def id, arguments -> (
      match (Term.global e.Session.core id).Term.definition with
      | Term.Primitive (Term.Partial_union endpoints) -> (
          match arguments with
          | _ :: i :: j :: _ :: left :: right :: _ ->
              union_boundary e ctx token endpoints i j left right
          | _ ->
              Session.fail e token
                (Session.text e token ^ " must be fully applied"))
      | Term.Primitive (Term.Kan (Term.Glue equiv_fun, names)) -> (
          match arguments with
          | la :: lt :: type_ :: face :: family :: equiv :: side :: base :: _ ->
              glue_boundary e ctx token names face side base (fun at value ->
                  Eval.glue_image e.core equiv_fun (at la) (at lt) (at type_)
                    (at family) (at equiv) value)
          | _ ->
              Session.fail e token
                (Session.text e token ^ " must be fully applied"))
      | Term.Primitive (Term.Kan (Term.Glue_universe transport, names)) -> (
          match arguments with
          | level :: face :: family :: _ :: side :: base :: _ ->
              glue_boundary e ctx token names face side base (fun at value ->
                  Eval.transport_back e.core names transport (at level)
                    (at family) value)
          | _ ->
              Session.fail e token
                (Session.text e token ^ " must be fully applied"))
      | Term.Primitive (Term.Kan (Term.Transport, names)) -> (
          match arguments with
          | level :: family :: face :: _ ->
              transport_side_condition e ctx token names level family face
          | _ ->
              Session.fail e token
                (Session.text e token ^ " must be fully applied"))
      | Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)) -> (
          match arguments with
          | _ :: type_ :: face :: sides :: base :: _ ->
              composition_base_condition e ctx token names type_ face sides base
          | _ ->
              Session.fail e token
                (Session.text e token ^ " must be fully applied"))
      | Term.Primitive (Term.Kan (Term.Composition _, names)) -> (
          (* Upstream's [checkPrimComp]: the same condition at [A i0]. *)
          match arguments with
          | _ :: family :: face :: sides :: base :: _ ->
              let type_ =
                Term.App (family, Term.Def names.Term.endpoints.zero)
              in
              composition_base_condition e ctx token names type_ face sides base
          | _ ->
              Session.fail e token
                (Session.text e token ^ " must be fully applied"))
      | _ -> ())
  | _ -> ()

(* A partial union must agree on the intersection even if reduction
   would select one of the sides at once. Compare the two checked terms
   before applying any further arguments to their result. *)
and union_boundary e ctx token endpoints i j left right =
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

and glue_boundary e ctx token names face side base image =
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

and transport_side_condition e ctx token names level family face =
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
and composition_base_condition e ctx token names type_ face sides base =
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

and endpoint endpoints positive =
  Term.VDef ((if positive then endpoints.Term.one else endpoints.zero), [])

(* A constructor pattern may refine an earlier slot with a term
   containing a later interval coordinate. Refresh from the first
   such definition so dependent sibling fields see the endpoint. *)
and refine_face (e : Session.state) (ctx : Session.ctx) slot value =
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
and face_contexts e ctx token endpoints face =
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

(* [λ { j (i = i0) → u ; j (i = i1) → v }] binds [j] and then is the
   system [λ { (i = i0) → u ; (i = i1) → v }], as upstream's pattern lambda
   computes. Every clause must bind the same variable, spelled alike, and
   end in face constraints. *)
and leading_variable e (clauses : Parse.lam_clause list) =
  let variable (clause : Parse.lam_clause) =
    match clause.patterns with
    | ({ form = Parse.Ident; _ } as pattern) :: (_ :: _ as rest)
      when pattern.first = pattern.last
           && (match Session.find_entity e pattern with
              | Some
                  ( Session.Constructors _ | Session.Synonym _
                  | Session.Ambiguous _ ) ->
                  false
              | _ -> true)
           && (face_clause { clause with patterns = rest }
              || leading_variable e [ { clause with patterns = rest } ] <> None
              ) ->
        Some (Session.text e pattern.first)
    | ({ form = Parse.Underscore; _ } as pattern) :: (_ :: _ as rest)
      when face_clause { clause with patterns = rest }
           || leading_variable e [ { clause with patterns = rest } ] <> None ->
        Some (Session.text e pattern.first)
    | _ -> None
  in
  match List.map variable clauses with
  | Some name :: rest when List.for_all (( = ) (Some name)) rest -> Some name
  | _ -> None

and check_variable_then_system ~check e ctx (expr : Parse.expr) clauses expected
    =
  let name = Option.get (leading_variable e clauses) in
  match Eval.force e.Session.core expected with
  | Term.VPi (binder, domain, closure)
    when binder.Term.visibility = Term.Explicit ->
      let binder = { binder with Term.name } in
      let inner =
        Session.bind e ctx (if name = "_" then "" else name) binder domain
      in
      let rest =
        List.map
          (fun (clause : Parse.lam_clause) ->
            { clause with patterns = List.tl clause.patterns })
          clauses
      in
      let body =
        check e inner
          { expr with form = Parse.Ext_lambda (None, rest) }
          (Eval.instantiate e.core closure
             (Term.VRigid (ctx.Context.level, [])))
      in
      Term.Lam (binder, body)
  | _ -> e.hooks.extended_lambda e ctx expr expected

(* A clause of a system: only face constraints, such as [(i = i0) (j = i1)]. *)
and face_clause (clause : Parse.lam_clause) =
  let face (pattern : Parse.expr) =
    match pattern.form with
    | Parse.Paren { form = Parse.Equal _; _ } -> true
    | _ -> false
  in
  clause.patterns <> [] && List.for_all face clause.patterns

and unannotated_lambda (expr : Parse.expr) =
  match expr.form with
  | Parse.Lambda ({ type_ = None; _ } :: _, _) -> true
  | Parse.Paren inner -> unannotated_lambda inner
  | _ -> false

(* A system [λ { (i = i0) → u ; (j = i1) → v }] checked against
   [.(o : IsOne φ) → A], the value of [Partial φ A] and [PartialP φ A].
   Each clause [ψ ↦ t] is a conjunction [ψ] of literals on interval
   variables. [t] is checked where those variables are their endpoints, as
   upstream substitutes them. The faces must cover [φ] exactly, and any two
   clauses must agree wherever both faces hold. The value is a chain of
   [primPOr], which picks a clause once its face is [i1]. Upstream compares
   partial elements on their domain only; agx compares them as written, which
   never equates more. *)
and check_system ~check (e : Session.state) ctx token
    (clauses : Parse.lam_clause list) expected =
  let core = e.core in
  let known name =
    match Session.builtin e name with
    | Some id -> id
    | None -> Session.fail e token ("a system needs the " ^ name ^ " builtin")
  in
  let is_one =
    match Session.builtin e "ISONE" with
    | Some id -> id
    | None -> Session.unsupported e token "cubical face constraints"
  in
  let interval = known "INTERVAL" in
  let binder, domain, face, closure =
    match Eval.force core expected with
    | Term.VPi (binder, domain, closure)
      when binder.Term.irrelevant && binder.visibility = Term.Explicit -> (
        match Eval.force core domain with
        | Term.VDef (id, [ Term.EApp face ]) when id = is_one ->
            let face = Eval.force_operand e.core face in
            (binder, domain, face, closure)
        | _ ->
            Session.fail e token
              ("a system needs a partial element type, not "
              ^ Session.show e ctx expected))
    | _ ->
        Session.fail e token
          ("a system needs a partial element type, not "
          ^ Session.show e ctx expected)
  in
  let zero = known "IZERO" and one = known "IONE" in
  let literal (pattern : Parse.expr) =
    match pattern.form with
    | Parse.Paren { form = Parse.Equal (variable, endpoint); _ } ->
        let index =
          match variable.form with
          | Parse.Ident when variable.first = variable.last ->
              Context.lookup ctx (Session.text e variable.first)
          | _ -> -1
        in
        let value =
          Session.eval e ctx (check e ctx endpoint (Term.VDef (interval, [])))
        in
        let positive =
          match Eval.force core value with
          | Term.VDef (id, []) when id = one -> true
          | Term.VDef (id, []) when id = zero -> false
          | _ ->
              Session.unsupported e endpoint.first
                "a face constraint whose endpoint is not i0 or i1"
        in
        if index < 0 then
          (* Setting a join to zero, for example, fixes both operands.
             A disjunction cannot describe a single clause context. *)
          let term = check e ctx variable (Term.VDef (interval, [])) in
          let face =
            if positive then term
            else Term.App (Term.Def (known "primINeg"), term)
          in
          let refuse () =
            Session.unsupported e variable.first
              "a face constraint that is not a single conjunction of interval \
               variables"
          in
          match Unify.interval_form core (Session.eval e ctx face) with
          | [ (_ :: _ as atoms) ] ->
              List.map
                (fun (atom, polarity) ->
                  Term.tick core;
                  match Eval.force core atom with
                  | Term.VRigid (slot, [])
                    when slot >= 0 && slot < ctx.Context.level
                         && Context.slot_bound ctx slot ->
                      (slot, polarity)
                  | _ -> refuse ())
                atoms
          | _ -> refuse ()
        else
          let slot = ctx.level - 1 - index in
          (* Decomposing a path constructor gives its interval a named
           alias. Restrict the original rigid coordinate, so every
           occurrence of it sees the same endpoint. *)
          let coordinate =
            match Eval.force_operand e.core (List.nth ctx.env index) with
            | Term.VRigid (level, [])
              when level >= 0 && level < slot
                   && Context.slot_bound ctx level
                   &&
                   match Context.slot_value e.core ctx level with
                   | Term.VRigid (actual, []) -> actual = level
                   | _ -> false ->
                level
            | value -> (
                match Eval.force core value with
                | Term.VRigid (level, []) when level = slot -> slot
                | _ ->
                    Session.unsupported e variable.first
                      "a face constraint on a variable that already has a value"
                )
          in
          (* In [∀ i → A [ _ ↦ λ { (i = i0) → ... } ]] the face
             may be the first use of the binder. As for compound
             expressions above, check its domain against the interval
             before restricting the context. *)
          let domain = Context.slot_type ctx slot in
          (match Eval.force core domain with
          | Term.VFlex _ ->
              ignore
                (Unify.try_equate core ctx.level domain
                   (Term.VDef (interval, [])))
          | _ -> ());
          (match Eval.force core domain with
          | Term.VDef (id, []) when id = interval -> ()
          | other ->
              Session.fail e variable.first
                (Printf.sprintf "%s is not of type I, but of type %s"
                   (Session.text e variable.first)
                   (Session.show e ctx other)));
          [ (coordinate, positive) ]
    | _ -> raise (Term.Internal "face constraint")
  in
  (* A face as a sorted list of literals, or [None] when it is empty. *)
  let merge left right =
    List.fold_left
      (fun face (slot, positive) ->
        match face with
        | None -> None
        | Some literals -> (
            match List.assoc_opt slot literals with
            | Some other when other <> positive -> None
            | Some _ -> face
            | None -> Some ((slot, positive) :: literals)))
      left right
  in
  let restrict literals =
    List.fold_left
      (fun ctx (slot, positive) ->
        refine_face e ctx slot
          (Term.VDef ((if positive then one else zero), [])))
      ctx literals
  in
  let checked =
    List.map
      (fun (clause : Parse.lam_clause) ->
        let first = List.hd clause.patterns in
        let literals =
          match merge (Some []) (List.concat_map literal clause.patterns) with
          | Some literals -> List.rev literals
          | None ->
              Session.unsupported e first.first
                "a face whose constraints contradict each other"
        in
        let body =
          match clause.body with
          | Some body -> body
          | None ->
              (* Only a clause with an absurd pattern has no body. *)
              raise (Term.Internal "a face clause without a body")
        in
        let inner = restrict literals in
        let proof =
          Eval.instantiate core closure (Term.VDef (Term.erased, []))
        in
        let inner =
          Session.bind e inner "" binder (Session.refresh e inner domain)
        in
        let term = check e inner body (Session.refresh e inner proof) in
        (literals, term))
      clauses
  in
  let variable slot = Term.Var (ctx.level - 1 - slot) in
  let operation id left right =
    Term.App (Term.App (Term.Def id, left), right)
  in
  let formula literals =
    match
      List.map
        (fun (slot, positive) ->
          if positive then variable slot
          else Term.App (Term.Def (known "primINeg"), variable slot))
        literals
    with
    | first :: rest -> List.fold_left (operation (known "primIMin")) first rest
    | [] -> raise (Term.Internal "empty face")
  in
  let faces = List.map (fun (literals, _) -> formula literals) checked in
  let join = known "primIMax" in
  let covered =
    match faces with
    | first :: rest -> List.fold_left (operation join) first rest
    | [] -> raise (Term.Internal "empty system")
  in
  (match Unify.equate core ctx.level face (Session.eval e ctx covered) with
  | () -> ()
  | exception Term.Mismatch ->
      Session.fail e token
        (Printf.sprintf "%s != %s of type I" (Session.show e ctx face)
           (Session.show_term e ctx covered)));
  (* Overlapping clauses agree where both faces hold. The common
     type guides comparison of functions, including record fields. *)
  let rec agree = function
    | [] -> ()
    | (literals, term) :: rest ->
        List.iter
          (fun (other_literals, other) ->
            match merge (Some literals) other_literals with
            | None -> ()
            | Some both -> (
                let shared = restrict both in
                let at term =
                  Eval.eval core
                    ({ Term.operand_raw = Term.VDef (Term.erased, []) }
                    :: shared.Context.env)
                    term
                in
                let left = at term and right = at other in
                Term.set_origin core token;
                try Unify.equate core ctx.level left right
                with Term.Mismatch -> (
                  let type_ =
                    Session.refresh e shared
                      (Eval.instantiate core closure
                         (Term.VDef (Term.erased, [])))
                  in
                  try
                    Unify.equate_argument core
                      ~variable_type:(stack_ fun slot ->
                        Context.slot_type shared slot)
                      ctx.level type_ left right
                  with Term.Mismatch ->
                    Session.fail e token
                      (Printf.sprintf "%s != %s of type %s"
                         (Session.show e shared left)
                         (Session.show e shared right)
                         (Session.show e shared type_)))))
          rest;
        agree rest
  in
  agree checked;
  let erased = Term.Def Term.erased in
  (* The kernel rechecks a postponed solution. Keep the result family
     of primPOr available for inferring its type in that check. *)
  let family =
    lazy
      (Term.Lam
         ( binder,
           Eval.quote core (ctx.level + 1)
             (Eval.instantiate core closure (Term.VRigid (ctx.level, []))) ))
  in
  let rec system = function
    | [ ((_, term), _) ] -> Term.Lam (binder, term)
    | ((_, term), face) :: rest ->
        let others =
          match List.map snd rest with
          | first :: more -> List.fold_left (operation join) first more
          | [] -> raise (Term.Internal "empty system")
        in
        List.fold_left
          (fun fn argument -> Term.App (fn, argument))
          (Term.Def (known "primPOr"))
          [
            erased;
            face;
            others;
            Lazy.force family;
            Term.Lam (binder, term);
            system rest;
          ]
    | [] -> raise (Term.Internal "empty system")
  in
  system (List.combine checked faces)
