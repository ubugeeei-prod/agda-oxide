(* {1 Forms} *)

let rec unannotated_lambda (expr : Parse.expr) =
  match expr.form with
  | Parse.Lambda ({ type_ = None; _ } :: _, _) -> true
  | Parse.Paren inner -> unannotated_lambda inner
  | _ -> false

(* A clause of a system: only face constraints, such as [(i = i0) (j = i1)]. *)
let face_clause (clause : Parse.lam_clause) =
  let face (pattern : Parse.expr) =
    match pattern.form with
    | Parse.Paren { form = Parse.Equal _; _ } -> true
    | _ -> false
  in
  clause.patterns <> [] && List.for_all face clause.patterns

(* [λ { j (i = i0) → u ; j (i = i1) → v }] binds [j] and then is the
   system [λ { (i = i0) → u ; (i = i1) → v }], as upstream's pattern lambda
   computes. Every clause must bind the same variable, spelled alike, and
   end in face constraints. *)
let rec leading_variable e (clauses : Parse.lam_clause list) =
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

let check_variable_then_system ~check e ctx (expr : Parse.expr) clauses expected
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

(* {1 Systems}

   A system [λ { (i = i0) → u ; (j = i1) → v }] checked against
   [.(o : IsOne φ) → A], the value of [Partial φ A] and [PartialP φ A].
   Each clause [ψ ↦ t] is a conjunction [ψ] of literals on interval
   variables. [t] is checked where those variables are their endpoints, as
   upstream substitutes them. The faces must cover [φ] exactly, and any two
   clauses must agree wherever both faces hold. The value is a chain of
   [primPOr], which picks a clause once its face is [i1]. Upstream compares
   partial elements on their domain only; agx compares them as written, which
   never equates more. *)

(* What a system is checked against: the domain, face and family of
   [.(o : IsOne face) → A], with the builtins its clauses are read by. *)
type target = {
  token : int;
  binder : Term.binder;
  domain : Term.value;
  face : Term.value;
  closure : Term.closure;
  interval : int;
  zero : int;
  one : int;
}

(* An interval variable at an endpoint: [i1] when [positive]. *)
type literal = { slot : int; positive : bool }

(* A checked clause: the conjunction of literals it is for, and its term
   under the proof that they hold. *)
type clause = { literals : literal list; term : Term.term }

let known e token name =
  match Session.builtin e name with
  | Some id -> id
  | None -> Session.fail e token ("a system needs the " ^ name ^ " builtin")

let target e ctx token expected =
  let core = e.Session.core in
  let is_one =
    match Session.builtin e "ISONE" with
    | Some id -> id
    | None -> Session.unsupported e token "cubical face constraints"
  in
  let interval = known e token "INTERVAL" in
  let refuse () =
    Session.fail e token
      ("a system needs a partial element type, not "
      ^ Session.show e ctx expected)
  in
  match Eval.force core expected with
  | Term.VPi (binder, domain, closure)
    when binder.Term.irrelevant && binder.visibility = Term.Explicit -> (
      match Eval.force core domain with
      | Term.VDef (id, [ Term.EApp face ]) when id = is_one ->
          let face = Eval.force_operand core face in
          let zero = known e token "IZERO" in
          let one = known e token "IONE" in
          { token; binder; domain; face; closure; interval; zero; one }
      | _ -> refuse ())
  | _ -> refuse ()

(* The family of the partial element, on its face. *)
let family e target =
  Eval.instantiate e.Session.core target.closure (Term.VDef (Term.erased, []))

(* {2 Literals} *)

let endpoint_is_one ~check e ctx target (endpoint : Parse.expr) =
  let interval = Term.VDef (target.interval, []) in
  let value = Session.eval e ctx (check e ctx endpoint interval) in
  match Eval.force e.Session.core value with
  | Term.VDef (id, []) when id = target.one -> true
  | Term.VDef (id, []) when id = target.zero -> false
  | _ ->
      Session.unsupported e endpoint.first
        "a face constraint whose endpoint is not i0 or i1"

(* Setting a join to zero, for example, fixes both operands. A disjunction
   cannot describe a single clause context. *)
let compound_literals ~check e ctx target (formula : Parse.expr) positive =
  let core = e.Session.core in
  let term = check e ctx formula (Term.VDef (target.interval, [])) in
  let face =
    if positive then term
    else Term.App (Term.Def (known e target.token "primINeg"), term)
  in
  let refuse () =
    Session.unsupported e formula.first
      "a face constraint that is not a single conjunction of interval variables"
  in
  match Unify.interval_form core (Session.eval e ctx face) with
  | [ (_ :: _ as atoms) ] ->
      List.map
        (fun (atom, positive) ->
          Term.tick core;
          match Eval.force core atom with
          | Term.VRigid (slot, [])
            when slot >= 0 && slot < ctx.Context.level
                 && Context.slot_bound ctx slot ->
              { slot; positive }
          | _ -> refuse ())
        atoms
  | _ -> refuse ()

(* Decomposing a path constructor gives its interval a named alias. Restrict
   the original rigid coordinate, so every occurrence of it sees the same
   endpoint. *)
let coordinate e ctx (variable : Parse.expr) index =
  let core = e.Session.core in
  let slot = ctx.Context.level - 1 - index in
  let unrestricted level =
    match Context.slot_value core ctx level with
    | Term.VRigid (actual, []) -> actual = level
    | _ -> false
  in
  match Eval.force_operand core (List.nth ctx.env index) with
  | Term.VRigid (level, [])
    when level >= 0 && level < slot
         && Context.slot_bound ctx level
         && unrestricted level ->
      level
  | value -> (
      match Eval.force core value with
      | Term.VRigid (level, []) when level = slot -> slot
      | _ ->
          Session.unsupported e variable.first
            "a face constraint on a variable that already has a value")

(* In [∀ i → A [ _ ↦ λ { (i = i0) → ... } ]] the face may be the first use of
   the binder. As for compound expressions above, check its domain against
   the interval before restricting the context. *)
let require_interval e ctx target (variable : Parse.expr) index =
  let core = e.Session.core in
  let domain = Context.slot_type ctx (ctx.Context.level - 1 - index) in
  (match Eval.force core domain with
  | Term.VFlex _ ->
      ignore
        (Unify.try_equate core ctx.level domain
           (Term.VDef (target.interval, [])))
  | _ -> ());
  match Eval.force core domain with
  | Term.VDef (id, []) when id = target.interval -> ()
  | other ->
      Session.fail e variable.first
        (Printf.sprintf "%s is not of type I, but of type %s"
           (Session.text e variable.first)
           (Session.show e ctx other))

(* The literals of one constraint, such as [(i = i0)]. *)
let constraint_literals ~check e ctx target (pattern : Parse.expr) =
  match pattern.form with
  | Parse.Paren { form = Parse.Equal (variable, endpoint); _ } ->
      let index =
        match variable.form with
        | Parse.Ident when variable.first = variable.last ->
            Context.lookup ctx (Session.text e variable.first)
        | _ -> -1
      in
      let positive = endpoint_is_one ~check e ctx target endpoint in
      if index < 0 then compound_literals ~check e ctx target variable positive
      else
        let slot = coordinate e ctx variable index in
        require_interval e ctx target variable index;
        [ { slot; positive } ]
  | _ -> raise (Term.Internal "face constraint")

(* The literals of both conjunctions, the last found first, or [None] when
   they contradict each other. *)
let conjoin left right =
  let add literals literal =
    let same_slot other = other.slot = literal.slot in
    match List.find_opt same_slot literals with
    | Some other when other.positive <> literal.positive -> None
    | Some _ -> Some literals
    | None -> Some (literal :: literals)
  in
  List.fold_left
    (fun face literal ->
      Option.bind face (fun literals -> add literals literal))
    (Some left) right

(* The context where the literals hold. *)
let restrict e ctx target literals =
  List.fold_left
    (fun ctx { slot; positive } ->
      let endpoint = if positive then target.one else target.zero in
      Expression_boundaries.refine_face e ctx slot (Term.VDef (endpoint, [])))
    ctx literals

(* {2 Clauses} *)

let check_clause ~check e ctx target (clause : Parse.lam_clause) =
  let literals =
    List.concat_map (constraint_literals ~check e ctx target) clause.patterns
  in
  let literals =
    match conjoin [] literals with
    | Some literals -> List.rev literals
    | None ->
        Session.unsupported e (List.hd clause.patterns).first
          "a face whose constraints contradict each other"
  in
  let body =
    match clause.body with
    | Some body -> body
    | None ->
        (* Only a clause with an absurd pattern has no body. *)
        raise (Term.Internal "a face clause without a body")
  in
  let inner = restrict e ctx target literals in
  let expected = family e target in
  let inner =
    Session.bind e inner "" target.binder
      (Session.refresh e inner target.domain)
  in
  let term = check e inner body (Session.refresh e inner expected) in
  { literals; term }

(* The clauses' terms are equal where both faces hold. The common type
   guides comparison of functions, including record fields. *)
let require_agreement e ctx target clause other =
  match conjoin clause.literals other.literals with
  | None -> ()
  | Some both -> (
      let core = e.Session.core in
      let shared = restrict e ctx target both in
      let at term =
        Eval.eval core
          ({ Term.operand_raw = Term.VDef (Term.erased, []) }
          :: shared.Context.env)
          term
      in
      let left = at clause.term and right = at other.term in
      Term.set_origin core target.token;
      try Unify.equate core ctx.Context.level left right
      with Term.Mismatch -> (
        let type_ = Session.refresh e shared (family e target) in
        try
          Unify.equate_argument core
            ~variable_type:(stack_ fun slot -> Context.slot_type shared slot)
            ctx.level type_ left right
        with Term.Mismatch ->
          Session.fail e target.token
            (Printf.sprintf "%s != %s of type %s"
               (Session.show e shared left)
               (Session.show e shared right)
               (Session.show e shared type_))))

let rec require_agreements e ctx target = function
  | [] -> ()
  | clause :: rest ->
      List.iter (require_agreement e ctx target clause) rest;
      require_agreements e ctx target rest

(* {2 Terms} *)

let operation id left right = Term.App (Term.App (Term.Def id, left), right)

let conjunction e ctx target literals =
  let literal { slot; positive } =
    let variable = Term.Var (ctx.Context.level - 1 - slot) in
    if positive then variable
    else Term.App (Term.Def (known e target.token "primINeg"), variable)
  in
  match List.map literal literals with
  | first :: rest ->
      List.fold_left (operation (known e target.token "primIMin")) first rest
  | [] -> raise (Term.Internal "empty face")

let union join = function
  | first :: rest -> List.fold_left (operation join) first rest
  | [] -> raise (Term.Internal "empty system")

(* The faces cover the face of the partial element exactly. *)
let require_cover e ctx target covered =
  match
    Unify.equate e.Session.core ctx.Context.level target.face
      (Session.eval e ctx covered)
  with
  | () -> ()
  | exception Term.Mismatch ->
      Session.fail e target.token
        (Printf.sprintf "%s != %s of type I"
           (Session.show e ctx target.face)
           (Session.show_term e ctx covered))

(* The chain of [primPOr] over clauses paired with their faces. *)
let chain e ctx target join branches =
  (* The kernel rechecks a postponed solution. Keep the result family
     of primPOr available for inferring its type in that check. *)
  let family =
    lazy
      (Term.Lam
         ( target.binder,
           Eval.quote e.Session.core (ctx.Context.level + 1)
             (Eval.instantiate e.core target.closure
                (Term.VRigid (ctx.level, []))) ))
  in
  let rec system = function
    | [ (clause, _) ] -> Term.Lam (target.binder, clause.term)
    | (clause, face) :: rest ->
        let others = union join (List.map snd rest) in
        List.fold_left
          (fun fn argument -> Term.App (fn, argument))
          (Term.Def (known e target.token "primPOr"))
          [
            Term.Def Term.erased;
            face;
            others;
            Lazy.force family;
            Term.Lam (target.binder, clause.term);
            system rest;
          ]
    | [] -> raise (Term.Internal "empty system")
  in
  system branches

let check_system ~check (e : Session.state) ctx token
    (clauses : Parse.lam_clause list) expected =
  let target = target e ctx token expected in
  let clauses = List.map (check_clause ~check e ctx target) clauses in
  let faces =
    List.map (fun clause -> conjunction e ctx target clause.literals) clauses
  in
  let join = known e token "primIMax" in
  require_cover e ctx target (union join faces);
  require_agreements e ctx target clauses;
  chain e ctx target join (List.combine clauses faces)
