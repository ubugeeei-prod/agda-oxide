(* Whether a lambda with clauses waits for a better known type. Its clauses
   split on constructors, so the types of what they split must be known. *)

let is_flexible = Lambda_waits.is_flexible

(* {1 The telescope} *)

(* Wait for a projected instance or a computation blocked by it, as
   in [Choice (n ≡ zero) (n ≡ index i)]. A rigid application mentioning
   the instance is still rigid. *)
let waits_for_projected_index e spine =
  let projected operand =
    match Eval.force e.Session.core (Eval.force_operand e.core operand) with
    | Term.VFlex (meta, Term.EProj _ :: _)
    | Term.VBlocked (_, Term.EProj _ :: _, meta)
      when meta >= 0 ->
        List.exists
          (fun goal ->
            Term.tick e.core;
            Metas.instance_meta goal = meta)
          e.instance_obligations
    | _ -> false
  in
  let equality = function
    | Term.EApp operand -> (
        Term.tick e.core;
        match Eval.force e.core (Eval.force_operand e.core operand) with
        | Term.VDef (id, Term.EApp right :: Term.EApp left :: _)
          when Session.builtin e "EQUALITY" = Some id ->
            projected left || projected right
        | _ -> false)
    | _ -> false
  in
  List.exists equality spine

(* In [(use (λ { here → … })) xs], xs can supply the missing list
   index of membership. The reversed spine ends with the parameters,
   which do not determine whether a constructor applies. *)
let rec flexible_index (e : Session.state) n = function
  | Term.EApp arg :: rest when n > 0 -> (
      Term.tick e.core;
      match Eval.force e.core (Eval.force_operand e.core arg) with
      | Term.VFlex _ -> true
      | Term.VCon (_, fields) when Options.erasure e.options ->
          (* A known cons can still hide an open element. A split can
             force a runtime binder to that meta applied to erased
             locals. Give the surrounding application a chance to
             determine the immediate fields before checking erasure. *)
          Eval.exists_value e.core (is_flexible e) fields
          || flexible_index e (n - 1) rest
      | _ -> flexible_index e (n - 1) rest)
  | _ -> false

(* Whether matching on an argument of this type has to wait. With
   [record_patterns] the clauses also look inside the argument. *)
let open_domain ~record_patterns (e : Session.state) level type_ =
  match Eval.force e.core type_ with
  | Term.VFlex _ -> true
  | _ when not record_patterns -> false
  (* The result of [mk] can fix [c] in a pattern on [El c].
     Replay only when a metavariable blocks the computation. *)
  | Term.VBlocked (_, _, blocker) -> blocker >= 0
  | Term.VDef (data, Term.EApp right :: Term.EApp left :: _)
    when Session.builtin e "EQUALITY" = Some data ->
      (* Matching [refl] in [{n} → ?x ≡ suc n] can depend on a
         later use of the result. Give the use a chance
         to determine the endpoint before splitting. *)
      let flexible operand =
        is_flexible e (Eval.force_operand e.core operand)
      in
      flexible left || flexible right
  | Term.VDef (data, (_ :: _ as spine)) as value -> (
      (* A known record head can hide a field whose type is still
         open. In [(_ , refl)] a later operand can supply the
         family of the second projection before the nested split. *)
      match Session.datatype_of e data with
      | Some { Term.record = true; defined = true; _ } ->
          Session.term_has_meta e (Eval.quote e.core level value)
      | Some { defined = true; indices; _ } when flexible_index e indices spine
        ->
          true
      | _ ->
          e.instance_postponing > 0
          && e.instance_obligations <> []
          && waits_for_projected_index e spine)
  | _ -> false

(* The result can depend on what the match on the variable at [level]
   learns, so the match waits for the result as well. *)
let open_result ~record_patterns (e : Session.state) level type_ =
  match Eval.force e.core type_ with
  | Term.VFlex _ -> true
  | Term.VDef (id, Term.EApp right :: Term.EApp left :: _)
    when record_patterns && Session.builtin e "EQUALITY" = Some id ->
      (* In [(x : I) → f x ≡ ?g x], a later proof can determine
         [g]. Splitting [x] first replaces the pattern variable
         with a constructor in the unknown function's spine. *)
      let right = Eval.force_operand e.core right in
      let left = Eval.force_operand e.core left in
      let pointwise side =
        match Eval.observed e.core (Eval.force e.core side) with
        | Term.VFlex
            (_, Term.EApp { Term.operand_raw = Term.VRigid (slot, []) } :: _) ->
            slot = level
        | _ -> false
      in
      pointwise right || pointwise left
  | _ -> false

(* A lambda with clauses cannot match on an argument whose type is still a
   metavariable. Agda postpones it until the type is known; here it waits
   with the ambiguous constructors, and is checked as it stands if nothing
   settles the type. A clause that only binds variables is checked now. *)
let waits_for_telescope ?(record_patterns = false) (e : Session.state) ctx
    expected =
  let rec telescope level type_ =
    match Eval.force e.core type_ with
    | Term.VFlex _ -> true
    | Term.VPi ({ visibility = Term.Explicit; _ }, domain, closure) ->
        open_domain ~record_patterns e level domain
        || open_result ~record_patterns e level
             (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | Term.VPi (_, _, closure) ->
        telescope (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | _ -> false
  in
  telescope ctx.Context.level expected

(* {1 The clauses} *)

(* Whether a pattern matches on its argument instead of naming it. *)
let rec is_split e (pattern : Parse.expr) =
  match pattern.form with
  | Parse.Underscore | Parse.Braces _ | Parse.Double_braces _ -> false
  | Parse.Paren inner -> is_split e inner
  | Parse.Ident when pattern.first = pattern.last -> (
      match Session.find_entity e pattern with
      | Some (Session.Constructors _ | Session.Synonym _ | Session.Ambiguous _)
        ->
          true
      | _ -> false)
  | _ -> true

let rec first_is_split e = function
  | [] -> false
  | Mixfix.Leaf { Parse.form = Braces _ | Double_braces _; _ } :: rest ->
      first_is_split e rest
  | Mixfix.Leaf pattern :: _ -> is_split e pattern
  | _ :: _ -> true

(* An accumulator can precede the first split. An absurd pattern can
   follow one, as in [λ where z _ → refl; w ()]. Its index may still
   depend on a later operand. Inspect aligned explicit binders with
   fresh variables, without guessing constructor refinements.
   [after_split] says that an earlier pattern of the clause splits. *)
let rec later_split_waits (e : Session.state) (ctx : Context.t) ~after_split
    level type_ = function
  | [] -> false
  | pattern :: rest -> (
      Term.tick e.core;
      match Eval.force e.core type_ with
      | Term.VPi ({ visibility = Term.Explicit; _ }, domain, body) -> (
          let next ~after_split =
            rest <> []
            && later_split_waits e ctx ~after_split (level + 1)
                 (Eval.instantiate e.core body (Term.VRigid (level, [])))
                 rest
          in
          let is_absurd = function
            | Mixfix.Leaf { Parse.form = Parse.Absurd; _ } -> true
            | _ -> false
          in
          match pattern with
          | Mixfix.Leaf { Parse.form = Braces _ | Double_braces _; _ } -> false
          | Mixfix.Leaf { form = Absurd; _ } ->
              Session.term_has_meta e (Eval.quote e.core level domain)
          | _ when after_split -> next ~after_split:true
          | Mixfix.Leaf ({ form = Parse.Ident | Parse.Underscore; _ } as atom)
            when not (is_split e atom) ->
              next ~after_split:false
          | _ ->
              (level > ctx.level
              &&
              match Eval.force e.core domain with
              | Term.VFlex _ -> true
              | Term.VBlocked (_, _, blocker) -> blocker >= 0
              | _ -> false)
              || (List.exists is_absurd rest && next ~after_split:true))
      | _ -> false)

(* Whether a clause splits an argument whose type is open. [blocked] says
   that the first visible argument, or the result after it, is. *)
let clause_waits e (ctx : Context.t) ~blocked expected
    (clause : Parse.lam_clause) =
  match clause.patterns with
  | [] -> false
  | [ pattern ] -> blocked && is_split e pattern
  (* The first atom of a mixfix constructor such as [ p ] can look
     like a variable. Use the same reading as the eventual split. *)
  | first :: _ as atoms ->
      (* A variable can precede a copattern. Its use determines whether
         the variable opens a path and which record the field projects. *)
      (blocked
      ||
      match first.form with
      | Parse.Ident | Parse.Underscore -> true
      | _ -> false)
      &&
      if Patterns.clause_projects e ctx clause then blocked
      else
        let arguments = Operators.resolve_pattern_arguments e ctx atoms in
        (blocked && first_is_split e arguments)
        || later_split_waits e ctx ~after_split:false ctx.level expected
             arguments

(* A written hidden constructor can split before the first visible
   domain. Later operands may determine the hidden carrier. Follow only
   aligned binders and leave implicit insertion to clause checking. *)
let rec hidden_split_waits (e : Session.state) level type_
    (patterns : Parse.expr list) =
  match patterns with
  | ({ form = Braces _ | Double_braces _; _ } as atom) :: rest -> (
      Term.tick e.core;
      let visibility, _, inner = Patterns.with_argument atom in
      match Eval.force e.core type_ with
      | Term.VFlex _ -> is_split e inner
      | Term.VPi (binder, domain, body) when visibility = binder.Term.visibility
        ->
          (is_split e inner && is_flexible e domain)
          || rest <> []
             && hidden_split_waits e (level + 1)
                  (Eval.instantiate e.core body (Term.VRigid (level, [])))
                  rest
      | _ -> false)
  | _ -> false

let waits_for_domain e (ctx : Context.t) (clauses : Parse.lam_clause list)
    expected =
  (* Even a variable-only pattern lambda needs a telescope before its
     clauses can be checked. A use can supply the entire function type. *)
  is_flexible e expected
  || List.exists
       (fun (clause : Parse.lam_clause) ->
         hidden_split_waits e ctx.level expected clause.patterns)
       clauses
  ||
  let blocked = waits_for_telescope ~record_patterns:true e ctx expected in
  List.exists (clause_waits e ctx ~blocked expected) clauses
