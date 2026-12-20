module Plan = struct
  (* An operand has a term or waits for its domain. *)
  type operand =
    | Ready of Term.term
    | Waiting of Operators.argument * Term.value * bool * bool
        (** the domain, irrelevance, and erasure *)
    | Constrained of Operators.argument * Term.value * Term.value
        (** the domain and placeholder *)
    | Erased_instance of int * Term.binder * Term.value * Term.term
        (** the call site, instance domain, and evidence metavariable *)

  type prepared_operands =
    | End
    | Prepared of {
        operand : operand @@ global;
        mutable delayed : bool;
        mutable checked : Term.term or_null;
        rest : prepared_operands;
      }

  (* The planner records operands in reverse order. Build the forward chain in
     the caller's region, where it lives across both checking phases. *)
  let[@zero_alloc strict] rec prepare_operands reversed (prepared @ local)
      = exclave_
    match reversed with
    | [] -> prepared
    | operand :: rest ->
        prepare_operands rest
          (stack_
            Prepared
              { operand; delayed = false; checked = Null; rest = prepared })

  (* The entire expected type can constrain the variables of a clause. *)
  let rec clause_lambda (expr : Parse.expr) =
    match expr.form with
    | Parse.Ext_lambda _ | Parse.Absurd_lambda _ -> true
    | Parse.Paren inner -> clause_lambda inner
    | _ -> false
end

include Plan

(* A function written out whose argument type is not known yet has
   nothing to check its body against: [λ v → v refl] cannot tell whether
   [v] takes a hidden argument first. The other arguments may settle
   that, so such a function waits for them. *)
let rec unknown_domain (e : Session.state) level type_ =
  match Eval.force e.Session.core type_ with
  | Term.VFlex _ -> true
  | Term.VPi (binder, domain, closure) ->
      if binder.Term.visibility = Term.Explicit then
        match Eval.force e.core domain with Term.VFlex _ -> true | _ -> false
      else
        unknown_domain e (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
  | _ -> false

let rec written_function (expr : Parse.expr) =
  match expr.form with
  | Parse.Lambda _ -> true
  | Parse.Paren inner -> written_function inner
  | _ -> false

(* In [apply (map (λ p → …)) xs], the type of [xs] can decide
   whether [p] takes hidden arguments or is a path. *)
let rec applied_lambda (expr : Parse.expr) =
  match expr.form with
  | Parse.Paren inner -> applied_lambda inner
  | Parse.Raw_app (_ :: arguments) -> List.exists written_function arguments
  | _ -> false

let rec unknown_result (e : Session.state) ~through_explicit level type_ =
  match Eval.force e.core type_ with
  | Term.VFlex _ -> true
  | Term.VPi (binder, _, closure) -> (
      let result = Eval.instantiate e.core closure (Term.VRigid (level, [])) in
      if through_explicit || binder.Term.visibility <> Term.Explicit then
        unknown_result e ~through_explicit (level + 1) result
      else
        match Eval.force e.core result with Term.VFlex _ -> true | _ -> false)
  | _ -> false

(* An absurd function needs its domain to be decidably empty. A
   metavariable in the domain may be solved by the result, as with
   [d ≢ n] against [Composite 4], so its check waits for that. *)
let rec absurd_function (expr : Parse.expr) =
  match expr.form with
  | Parse.Absurd_lambda _ -> true
  | Parse.Paren inner -> absurd_function inner
  | _ -> false

let rec has_meta = function
  | Term.Meta _ -> true
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      false
  | Term.Lam (_, body) | Term.Proj (body, _, _) -> has_meta body
  | Term.Pi (_, domain, body) | Term.App (domain, body) ->
      has_meta domain || has_meta body
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      has_meta level

(* A composition can carry a pattern lambda inside one of its operands. *)
let rec contains_clause (expr : Parse.expr) =
  match expr.form with
  | Parse.Ext_lambda _ | Parse.Absurd_lambda _ -> true
  | Parse.Paren inner -> contains_clause inner
  | Parse.Raw_app atoms -> List.exists contains_clause atoms
  | _ -> false

let rec clausal_operand = function
  | Mixfix.Leaf atom -> contains_clause atom
  | Mixfix.Apply (head, arguments) ->
      clausal_operand head || List.exists clausal_operand arguments
  | Mixfix.Operator (_, _, arguments)
  | Mixfix.Section (_, _, _, arguments)
  | Mixfix.Section_ends (_, _, _, arguments)
  | Mixfix.Section_holes (_, _, _, arguments) ->
      List.exists clausal_operand arguments
  | Mixfix.Section_operand _ -> false

(* A later operand can determine the record of an overloaded field,
   as in [iterate tail stream n]. Local names still shadow fields. *)
let rec operand_entity (e : Session.state) (ctx : Context.t) (expr : Parse.expr)
    =
  match expr.form with
  | Parse.Paren inner -> operand_entity e ctx inner
  | Parse.Ident
    when expr.first <> expr.last
         || Context.lookup ctx (Session.text e expr.first) < 0 ->
      Session.find_entity e expr
  | _ -> None

let overloaded_field (e : Session.state) = function
  | Some (Session.Ambiguous _ as entity) ->
      Option.is_some (Session.field_candidates e entity)
  | _ -> false

(* Expanding a pattern synonym builds checked operands with callbacks.
   An overloaded constructor cannot retain those for a postponed check.
   Delay the written synonym instead, before expansion. *)
let overloaded_synonym = function
  | Some
      (Session.Synonym
        [ { Session.stands_for = Session.P_con (_ :: _ :: _, _, _); _ } ])
  | Some (Session.Synonym (_ :: _ :: _)) ->
      true
  | _ -> false

let rec needs_operand_type (e : Session.state) (ctx : Context.t)
    (atom : Parse.expr) =
  match atom.form with
  | Parse.Paren inner ->
      Term.tick e.core;
      needs_operand_type e ctx inner
  | Parse.Raw_app (head :: _) -> overloaded_synonym (operand_entity e ctx head)
  | _ ->
      let entity = operand_entity e ctx atom in
      overloaded_field e entity || overloaded_synonym entity

(* In [ap (λ h → h {x}) p], the type of [p] supplies the hidden
   telescope of [h]. Keep the lambda as a constrained operand until
   the later arguments have been checked, without guessing a Pi. *)
let rec hidden_application ~partial (e : Session.state) (atom : Parse.expr) =
  match atom.form with
  | Parse.Paren inner ->
      Term.tick e.core;
      hidden_application ~partial e inner
  (* In [ap (λ f xs x → f (extend xs x)) p], the operand of [f]
     can itself have a hidden binder. Checking it before [p] supplies
     the domain of [f] would specialize that binder too soon. *)
  | Parse.Lambda
      ( {
          visibility = Explicit;
          names = [ name ];
          type_ = None;
          pattern = None;
          _;
        }
        :: _ :: _,
        {
          form =
            Parse.Raw_app
              [
                { form = Parse.Ident; first; last };
                {
                  form = Parse.Paren { form = Parse.Raw_app (_ :: _ :: _); _ };
                  _;
                };
              ];
          _;
        } ) ->
      first = last && String.equal (Session.text e first) (Session.text e name)
  | Parse.Lambda
      ( [
          {
            visibility = Explicit;
            names = [ name ];
            type_ = None;
            pattern = None;
            _;
          };
        ],
        {
          form =
            Parse.Raw_app ({ form = Parse.Ident; first; last } :: operand :: _);
          _;
        } ) ->
      first = last
      && String.equal (Session.text e first) (Session.text e name)
      && (partial
         ||
         match operand.form with
         | Parse.Braces _ | Parse.Double_braces _ -> true
         | _ -> false)
  | _ -> false

let needs_hidden_domain ~partial (e : Session.state) tree domain =
  match tree with
  | Mixfix.Leaf atom when hidden_application ~partial e atom -> (
      match Eval.force e.core domain with
      | Term.VPi ({ Term.visibility = Term.Explicit; _ }, input, _) -> (
          match Eval.force e.core input with Term.VFlex _ -> true | _ -> false)
      | _ -> false)
  | _ -> false

(* In [cong (λ f → f _ _) $ p], the proof [p] supplies the domain of
   the partially applied map. Even a written explicit argument can
   require an implicit argument to be inserted before it. *)
let partial_mapper (e : Session.state) = function
  | Mixfix.Apply
      (Mixfix.Leaf { Parse.form = Parse.Ident; _ }, [ Mixfix.Leaf atom ]) ->
      hidden_application ~partial:true e atom
  | _ -> false

(* In a map such as [λ x → λ where .fst → x .field; …], the
   projections of x need the domain of the outer lambda first. *)
let returns_clauses (e : Session.state) = function
  | Mixfix.Leaf atom ->
      let rec nested (expr : Parse.expr) =
        match expr.form with
        | Parse.Lambda (_, body) -> clause_lambda body
        | Parse.Paren inner ->
            Term.tick e.core;
            nested inner
        | _ -> false
      in
      nested atom
  | _ -> false

let rec operand_kind (e : Session.state) (ctx : Context.t) = function
  | Mixfix.Section _ | Mixfix.Section_ends _ | Mixfix.Section_holes _ ->
      `Section
  (* A pattern binder projects its fields just like a clause. Let the
     target fix the carrier before inferring families from those fields. *)
  | Mixfix.Leaf
      {
        Parse.form =
          Parse.Lambda
            ( { pattern = Some _; visibility = Explicit; type_ = None; _ } :: _,
              _ );
        _;
      } ->
      `Clauses
  | Mixfix.Leaf { Parse.form = Parse.Lambda (_, body); _ }
    when clause_lambda body ->
      `Clauses
  | Mixfix.Leaf { Parse.form = Parse.Ext_lambda _ | Parse.Absurd_lambda _; _ }
    ->
      `Clauses
  | Mixfix.Leaf { Parse.form = Parse.Paren inner; _ } ->
      Term.tick e.core;
      operand_kind e ctx (Operators.tree_of e ctx inner)
  | _ -> `Other

(* In path induction the motive can return a function with hidden
   binders. Compare the result before inserting the base case's
   implicit arguments, so they can refer to those binders. *)
let delayed_base (e : Session.state) (ctx : Context.t) expected tree domain =
  let rec hidden_result = function
    | Term.Pi (binder, _, body) ->
        Term.tick e.core;
        binder.Term.visibility = Term.Implicit
        || (binder.visibility = Term.Explicit && hidden_result body)
    | _ -> false
  in
  let rec base (atom : Parse.expr) =
    match atom.form with
    | Parse.Paren inner ->
        Term.tick e.core;
        base inner
    | Parse.Raw_app (_ :: _ :: _) -> true
    | Parse.Ident -> (
        match operand_entity e ctx atom with
        | Some (Session.Global { id; _ }) -> (
            match (Term.global e.core id).Term.type_ with
            | Term.Pi ({ Term.visibility = Term.Implicit; _ }, _, _) -> true
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  match (domain, expected) with
  | Term.VFlex _, Term.VPi ({ Term.visibility = Term.Explicit; _ }, _, closure)
    when Options.cubical e.options <> `None && hidden_result closure.Term.body
    -> (
      match Eval.force e.core domain with
      | Term.VFlex (_, _ :: _) -> (
          (* A partially applied base can still take implicit arguments.
             Nested eliminators need the outer motive for the same reason. *)
          match tree with
          | Mixfix.Leaf atom -> base atom
          | Mixfix.Apply _ | Mixfix.Operator _ -> true
          | _ -> false)
      | _ -> false)
  | _ -> false

(* In [f <$> xs ⊛ ys], [ys] can supply the domain of the function
   inside the first operand. Check it before matching on an argument
   with a still unknown type in the body of [f]. *)
let wrapped_function (e : Session.state) = function
  | Term.VDef (_, Term.EApp payload :: _) -> (
      match payload.Term.operand_raw with
      | Term.VPi ({ visibility = Term.Explicit; _ }, input, _) -> (
          match Eval.force e.core input with Term.VFlex _ -> true | _ -> false)
      | _ -> false)
  | _ -> false

let macro_head (e : Session.state) ctx atom =
  let rec head (expr : Parse.expr) =
    match expr.form with
    | Parse.Paren inner -> head inner
    | Parse.Raw_app (fn :: _) -> head fn
    | _ -> Option.is_some (Head_names.macro_entity e ctx expr)
  in
  Session.Ids.length e.session.macros > 0 && head atom

let macro_operand e ctx = function
  | {
      Operators.arg_tree = Mixfix.Leaf atom | Mixfix.Apply (Mixfix.Leaf atom, _);
      arg_checker = None;
      arg_binders = [];
      arg_visibility = Term.Explicit;
      _;
    } ->
      macro_head e ctx atom
  | _ -> false

(* A proof macro can need both endpoints before a composition instance
   determines the relation. Search only for this direct class argument. *)
let open_relation (e : Session.state) domain =
  match Eval.force e.core domain with
  | Term.VFlex (id, Term.EApp _ :: Term.EApp _ :: _)
    when Options.cubical e.options <> `None ->
      Some id
  | _ -> None

let check_operand check (e : Session.state) ctx fn arg domain =
  if Session.Ids.length e.session.macros > 0 && macro_operand e ctx arg then (
    Option.iter
      (fun id -> ignore (Instances.resolve_index e fn id))
      (open_relation e domain);
    let rec first (expr : Parse.expr) =
      match expr.form with
      | Parse.Paren inner -> first inner
      | Parse.Raw_app (head :: _) -> first head
      | _ -> expr.first
    in
    let token =
      match arg.arg_tree with
      | Mixfix.Leaf atom | Mixfix.Apply (Mixfix.Leaf atom, _) -> first atom
      | tree -> Operators.tree_token e tree
    in
    let previous = e.operand_goal in
    e.operand_goal <- Some (token, fn, domain);
    Fun.protect
      ~finally:(fun () -> e.operand_goal <- previous)
      (fun () -> check e ctx arg domain))
  else check e ctx arg domain

(* A delayed proof can inspect its domain once the preceding operands
   are available and both endpoints have been constrained. *)
let check_delayed check checked e ctx term = function
  | Waiting (argument, domain, false, false) ->
      check_operand check e ctx term argument domain
  | operand -> checked operand

let check_waiting check e ctx term arguments arg domain =
  match (term, arguments) with
  | Term.Var _, [ only ] when only == arg ->
      check_operand check e ctx term arg domain
  | _ -> check e ctx arg domain

(* In [subst P (solve R) z] and [subst2 P p (solve R) z], keep
   planning after P. The final argument z and the expected result
   can determine the two endpoints of the proof. *)
let before_macro (e : Session.state) ctx domain rest =
  match (domain, rest) with
  | Term.VPi _, proof :: (_ :: _ as later) -> (
      macro_operand e ctx proof
      ||
      match later with
      | second :: _ :: _ -> macro_operand e ctx second
      | _ -> false)
  | _ -> false

(* In [cong f (solve R)] check f first. The path appears in the
   dependent result family, so keep a typed placeholder for it while
   comparing the two images. Check the proof against that placeholder. *)
let maps_macro e ctx domain expected rest =
  match (domain, rest) with
  | Term.VPi _, proof :: _ ->
      macro_operand e ctx proof && Option.is_some (Session.path_type e expected)
  | _ -> false

let path_macro e ctx domain argument =
  macro_operand e ctx argument && Option.is_some (Session.path_type e domain)

(* In [subst P (solve R) ∘ f] the last argument to the consumer is a
   proof macro. The producer and the type of the composition give the
   macro its endpoints. Only inspect the direct argument of the call. *)
let macro_consumer (e : Session.state) ctx tree =
  let rec written (expr : Parse.expr) =
    match expr.form with
    | Parse.Paren inner -> written inner
    | Parse.Raw_app (_ :: arguments) -> List.exists (macro_head e ctx) arguments
    | _ -> false
  in
  let argument = function
    | Mixfix.Leaf atom | Mixfix.Apply (Mixfix.Leaf atom, _) ->
        macro_head e ctx atom
    | _ -> false
  in
  Session.Ids.length e.session.macros > 0
  &&
  match tree with
  | Mixfix.Leaf atom -> written atom
  | Mixfix.Apply (_, arguments) -> List.exists argument arguments
  | _ -> false

let proof_operand e ctx (argument : Operators.argument) =
  macro_operand e ctx argument
  ||
  match argument.arg_tree with
  | Mixfix.Operator (_, _, arguments) ->
      List.exists
        (function Mixfix.Leaf atom -> macro_head e ctx atom | _ -> false)
        arguments
  | tree -> macro_consumer e ctx tree

let equality_goal e domain =
  Option.is_some (Session.path_type e domain)
  ||
  match Eval.force e.Session.core domain with
  | Term.VDef (id, _) -> Session.builtin e "EQUALITY" = Some id
  | _ -> false

(* A later argument can determine a shared index or the carrier of
   a product inspected by a proof macro. *)
let indexed_proof e domain =
  equality_goal e domain
  ||
  match Eval.force e.Session.core domain with
  | Term.VPi ({ visibility = Term.Explicit; _ }, _, _)
    when Options.cubical e.options <> `None ->
      true
  | Term.VDef (id, Term.EApp _ :: Term.EApp _ :: _) when id <> Term.erased -> (
      match (Term.global e.core id).definition with
      | Term.Datatype _ -> true
      | _ -> false)
  | _ -> false

(* In a relation on functions, a written implicit binder fixes the
   visibility of the shared carrier. Waiting for a bare function on
   the other side would insert its hidden argument first. *)
let rec implicit_function (atom : Parse.expr) =
  match atom.form with
  | Parse.Paren inner -> implicit_function inner
  | Parse.Lambda
      ( {
          visibility = Implicit;
          pattern = None;
          names = [ _ ];
          type_ = None;
          irrelevant = false;
          erasure;
          tactic = None;
          _;
        }
        :: _,
        _ ) ->
      not (Parse.is_erased erasure)
  | _ -> false

(* A section binds the open operand like a lambda. For example the
   eliminator's result in [[ inj₁ ∘_ , inj₂ ∘_ ]] can tell us that
   both missing operands start with implicit binders. *)
let waits (e : Session.state) (ctx : Context.t) expected = function
  | Waiting
      ( {
          Operators.arg_tree = Mixfix.Leaf atom;
          arg_checker = None;
          arg_binders = [];
          _;
        },
        domain,
        false,
        false )
    when implicit_function atom
         &&
         match (Eval.force e.core domain, Eval.force e.core expected) with
         | Term.VFlex _, Term.VSort _ -> true
         | _ -> false ->
      false
  | Waiting
      ( { Operators.arg_tree; arg_checker = None; arg_binders = []; _ },
        Term.VPi ({ Term.visibility = Term.Implicit; _ }, _, _),
        false,
        false )
    when macro_consumer e ctx arg_tree ->
      true
  | Waiting
      ( { Operators.arg_tree = Mixfix.Operator _; arg_checker = None; _ },
        domain,
        false,
        false )
    when wrapped_function e domain ->
      true
  | Waiting
      ( ({ Operators.arg_tree = Mixfix.Operator _; arg_checker = None; _ } as arg),
        domain,
        false,
        false )
    when Session.Ids.length e.session.macros > 0
         && proof_operand e ctx arg && equality_goal e domain ->
      true
  | Waiting (argument, domain, _, _)
    when macro_operand e ctx argument
         && (indexed_proof e domain || Option.is_some (open_relation e domain))
    ->
      true
  | Constrained _ | Erased_instance _ -> true
  (* Checking an eliminator branch against an open motive can postpone
     an equality. Its result can first determine the motive, so the branch
     can use size subtyping instead. *)
  | Waiting
      ( { Operators.arg_checker = None; _ },
        Term.VPi ({ Term.visibility = Term.Explicit; _ }, _, body),
        false,
        false )
    when Sizes.active e
         && (match Eval.force e.core expected with
            | Term.VPi _ -> true
            | _ -> false)
         &&
         match
           Eval.force e.core
             (Eval.instantiate e.core body (Term.VRigid (ctx.level, [])))
         with
         | Term.VFlex (_, Term.EApp arg :: _) -> (
             match Eval.force e.core (Eval.force_operand e.core arg) with
             | Term.VCon _ -> true
             | _ -> false)
         | _ -> false ->
      true
  | Waiting
      ( { Operators.arg_tree; arg_checker = None; arg_binders = []; _ },
        domain,
        false,
        false )
    when partial_mapper e arg_tree ->
      unknown_domain e ctx.level domain
  | Waiting
      ( {
          Operators.arg_tree =
            ( Mixfix.Section _ | Mixfix.Section_ends _ | Mixfix.Section_holes _
            | Mixfix.Leaf { form = Parse.Paren _; _ } ) as tree;
          arg_binders = [];
          arg_checker = None;
          _;
        },
        domain,
        _,
        _ )
    when unknown_domain e ctx.Context.level domain
         && operand_kind e ctx tree = `Section ->
      true
  | Waiting
      ( { Operators.arg_tree; arg_binders = []; arg_checker = None; _ },
        domain,
        _,
        _ )
    when delayed_base e ctx expected arg_tree domain ->
      true
  | Waiting
      ({ Operators.arg_tree = Mixfix.Leaf atom; arg_checker; _ }, domain, _, _)
    when arg_checker = None || clause_lambda atom ->
      (* Reflected clauses also need the result before matching an index.
         In [{x y : ?A} → f x ≡ f y → x ≡ y], a written lambda
         needs the hidden domain too. Its result may determine ?A as
         an eta record before the body compares x and y. *)
      (macro_head e ctx atom && indexed_proof e domain)
      || written_function atom
         && (unknown_domain e ctx.level domain
            ||
            match Eval.force e.core domain with
            | Term.VPi ({ Term.visibility = Term.Implicit; _ }, input, _) -> (
                match Eval.force e.core input with
                | Term.VFlex _ -> true
                | _ -> false)
            | _ -> false)
      || (match domain with
         | Term.VPi _ | Term.VFlex _ ->
             unknown_domain e ctx.level domain && needs_operand_type e ctx atom
         | _ -> false)
      || (applied_lambda atom
         &&
         match Eval.force e.core domain with
         | Term.VPi _ -> unknown_domain e ctx.level domain
         | _ -> false)
      || clause_lambda atom
         && (unknown_domain e ctx.level domain
            || unknown_result e ~through_explicit:false ctx.level domain
            || has_meta (Session.quote e ctx domain))
      || contains_clause atom
         && unknown_result e ~through_explicit:true ctx.level domain
      || (absurd_function atom && has_meta (Session.quote e ctx domain))
  | Waiting ({ Operators.arg_tree; arg_checker = None; _ }, domain, _, _) ->
      clausal_operand arg_tree
      && unknown_result e ~through_explicit:true ctx.level domain
  | Waiting
      ({ Operators.arg_binders = _ :: _; arg_checker = Some _; _ }, domain, _, _)
    ->
      unknown_domain e ctx.level domain
  | _ -> false

(* When a preceding map still has a placeholder, checking its inverse
   law eagerly can postpone the equation between the two endpoints
   without their common type. At a singleton record that loses eta
   for the projected fields. Let the map settle before the lambda. *)
let singleton_lambda (e : Session.state) (ctx : Context.t) = function
  | Waiting
      ( { Operators.arg_tree = Mixfix.Leaf atom; arg_checker = None; _ },
        domain,
        false,
        false )
    when written_function atom -> (
      match Eval.force e.core domain with
      | Term.VPi ({ Term.visibility = Term.Explicit; _ }, input, _) ->
          Unify.eta_unit_type e.core ctx.level input
      | _ -> false)
  | _ -> false

let rec has_delayed_clauses (operands @ local) =
  match operands with
  | End -> false
  | Prepared entry ->
      (entry.delayed
      &&
      match entry.operand with
      | Waiting (argument, _, _, _) -> clausal_operand argument.arg_tree
      | _ -> false)
      || has_delayed_clauses entry.rest
