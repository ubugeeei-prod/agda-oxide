module Operands = Head_operands
include Operands.Plan

(* A closed global can use a fresh variable only through an argument.
   Rule out a dependency on a retained call before expanding its image.
   An argument containing the variable might still be discarded. *)
let depends_on_input core level closure =
  let result = Eval.instantiate core closure (Term.VRigid (level, [])) in
  let expanded () = Term.free_in 0 (Eval.quote core (level + 1) result) in
  match result with
  | Term.VCall _
    when core.call_inference = Term.Lossy
         && core.operand_capture = None
         && not (Eval.rewriting_active core) ->
      Term.free_in 0 (Eval.quote_signature core (level + 1) result)
      && expanded ()
  | _ -> expanded ()

(* For [forward e (refl _)] the target can determine both endpoints
   before reflexivity identifies their images. Require the record to
   carry the input and result as its last two parameters. *)
let pending_endpoint = function
  | Mixfix.Leaf
      {
        Parse.form =
          Parse.Paren
            { form = Parse.Raw_app [ _; { form = Parse.Underscore; _ } ]; _ };
        _;
      }
  | Mixfix.Apply (_, [ Mixfix.Leaf { form = Parse.Underscore; _ } ]) ->
      true
  | _ -> false

let projection_target (e : Session.state) (ctx : Context.t) operands result
    expected =
  match operands with
  | Waiting (proof, input, false, false)
    :: Waiting (_, record, false, false)
    :: _
    when pending_endpoint proof.arg_tree -> (
      match (Eval.force e.core result, Eval.force e.core record) with
      | Term.VFlex _, Term.VDef (id, Term.EApp output :: Term.EApp domain :: _)
        when id <> Term.erased -> (
          match (Session.datatype_of e id, Eval.force e.core expected) with
          | ( Some { Term.record = true; _ },
              ( Term.VRigid (_, Term.EApp _ :: Term.EApp _ :: _)
              | Term.VDef (_, Term.EApp _ :: Term.EApp _ :: _) ) )
            when Unify.convertible e.core ctx.level result
                   (Eval.force_operand e.core output)
                 && Unify.convertible e.core ctx.level input
                      (Eval.force_operand e.core domain) ->
              ignore (Unify.try_equate e.core ctx.level result expected)
          | _ -> ())
      | _ -> ())
  | _ -> ()

(* When a generalized variable is used again, preserve the family from
   its first use. A later map may have introduced holes under an implicit
   lambda. Prefer solving those to moving the family under that binder. *)
let check_result (e : Session.state) ctx token term inferred expected =
  match e.generalizing with
  | Some { created = (id, _, _) :: _; _ }
    when match Term.spine_view [] term with
         | Term.Meta head, _ -> head = id
         | _ -> false ->
      let saved = e.core.signature_mark in
      e.core.signature_mark <- id + 1;
      Fun.protect
        ~finally:(fun () -> e.core.signature_mark <- saved)
        (fun () -> Sizes.subtype e ctx token inferred expected)
  | _ -> Sizes.subtype e ctx token inferred expected

(* [r .π] is a projection, not an operand. *)
let operand (argument : Operators.argument) =
  match argument.arg_tree with
  | Mixfix.Leaf { form = Parse.Dot _; _ } -> false
  | _ -> true

let named_operand = function
  | Mixfix.Leaf { Parse.form = Parse.Ident; _ }
  | Mixfix.Apply (Mixfix.Leaf { form = Parse.Ident; _ }, _) ->
      true
  | Mixfix.Leaf { form = Parse.Paren inner; _ } -> (
      match inner.form with
      | Parse.Raw_app ({ form = Parse.Ident; _ } :: _ :: _) -> true
      | _ -> false)
  | _ -> false

(* In [lift p a : F ?n], the proof [p : R ?m ?n] can determine
   both the type [F ?m] of [a] and the hidden arguments of the result.
   Check that proof before trying to match the still blocked result. *)
let supplies_indices (e : Session.state) ctx family target = function
  | Waiting (value, domain, false, false)
    :: Waiting (proof, relation, false, false)
    :: earlier
    when named_operand value.arg_tree
         && List.for_all (function Ready _ -> true | _ -> false) earlier
         && (not (Operands.macro_operand e ctx proof))
         && not (Operands.macro_operand e ctx value) -> (
      match Eval.force e.core domain with
      | Term.VBlocked (id, _, source) when family = id && source >= 0 -> (
          let index operand expected =
            match Eval.force e.core (Eval.force_operand e.core operand) with
            | Term.VFlex (meta, _) -> meta = expected
            | _ -> false
          in
          match Eval.force e.core relation with
          | Term.VDef (_, Term.EApp n :: Term.EApp m :: _) ->
              index m source && index n target
          | _ -> false)
      | _ -> false)
  | _ -> false

let is_overloaded = function
  | Some (Session.Constructors (_ :: _ :: _)) -> true
  | _ -> false

let rec overloaded (e : Session.state) (ctx : Context.t) ~bare ~synonym tree =
  match tree with
  | Mixfix.Section_operand _ -> false
  | Mixfix.Apply (head, _) -> overloaded e ctx ~bare:true ~synonym:false head
  | Mixfix.Operator (name, origin, _)
  | Mixfix.Section (_, name, origin, _)
  | Mixfix.Section_ends (name, origin, _, _)
  | Mixfix.Section_holes (name, origin, _, _) ->
      let scope =
        if Operators.qualified_operator origin then Session.qualifier e origin
        else if Context.lookup ctx name < 0 then Some e.scope
        else None
      in
      is_overloaded
        (Option.bind scope (fun scope ->
             Option.map
               (fun entry -> entry.Scope.entity)
               (Scope.find scope name)))
  | Mixfix.Leaf atom -> (
      match atom.form with
      | Parse.Paren inner ->
          overloaded e ctx ~bare ~synonym (Operators.tree_of e ctx inner)
      | Parse.Ident ->
          let entity = Operands.operand_entity e ctx atom in
          (bare && is_overloaded entity)
          || Operands.overloaded_field e entity
          || (synonym && Operands.overloaded_synonym entity)
      | _ -> false)

let has_lambda (argument : Operators.argument) =
  match argument.arg_tree with
  | Mixfix.Leaf atom ->
      Operands.written_function atom || Operands.clause_lambda atom
  | _ -> false

(* Like a written lambda, a constructor section can need the carrier
   of the next path before its missing argument selects a datatype. *)
let path_map (e : Session.state) ctx (argument : Operators.argument) =
  let rec section = function
    | Mixfix.Leaf { Parse.form = Parse.Paren inner; _ } ->
        Term.tick e.core;
        section (Operators.tree_of e ctx inner)
    | (Mixfix.Section _ | Mixfix.Section_ends _ | Mixfix.Section_holes _) as
      tree ->
        overloaded e ctx ~bare:false ~synonym:false tree
    | _ -> false
  in
  has_lambda argument
  || argument.arg_binders = []
     && argument.arg_checker = None
     && section argument.arg_tree

let has_clauses (argument : Operators.argument) =
  match argument with
  | { arg_tree = Mixfix.Leaf atom; arg_checker = None; _ } ->
      Operands.clause_lambda atom
  | _ -> false

(* After a named hidden argument, intervening indices can leave holes
   in a continuation. The application result may determine those holes
   before the final pattern lambda opens a nested definition. *)
let clause_suffix (e : Session.state) ~indexed arguments =
  let rec split count = function
    | [ last ] when has_clauses last -> Some (List.take count arguments, last)
    | _ :: (_ :: _ as rest) ->
        Term.tick e.core;
        split (count + 1) rest
    | _ -> None
  in
  match arguments with
  | [ a; b; last ] when indexed -> Some ([ a; b ], last)
  | [
   ({ Operators.arg_visibility = Term.Explicit; _ } as index);
   ({ arg_visibility = Term.Explicit; arg_tree = Mixfix.Leaf atom; _ } as motive);
   ({ arg_visibility = Term.Explicit; _ } as last);
  ]
    when has_clauses last && Operands.written_function atom ->
      (* In [case x return (λ _ → T) of λ where …], the expected result
         can determine a constructor in T before the clauses split x. *)
      Some ([ index; motive ], last)
  | { Operators.arg_visibility = Term.Implicit; arg_name = Some _; _ }
    :: _ :: _ :: _ ->
      split 0 arguments
  | _ -> None

(* In [fold step (λ x → ...) xs y], the result B is itself applied.
   The seed can reveal B's telescope before the pattern lambda tries
   to match an extra argument. Check the trailing arguments against
   that telescope so the expected result can resolve overloaded names
   in the step. Keep every operand in its written slot. *)
let supply_result (e : Session.state) (ctx : Context.t) result operands
    arguments (checked @ local) =
  let rec supply result operands (args : Operators.argument list) =
    match (Eval.force e.core result, args) with
    | ( Term.VPi
          ( { visibility = Term.Explicit; irrelevant = false; erased = false; _ },
            domain,
            closure ),
        ({
           arg_visibility = Term.Explicit;
           arg_name = None;
           arg_checker = None;
           arg_binders = [];
           _;
         } as arg)
        :: rest )
      when operand arg ->
        let term = checked (Waiting (arg, domain, false, false)) in
        supply
          (Eval.instantiate e.core closure (Session.eval e ctx term))
          (Ready term :: operands) rest
    | _ -> Some (result, args, operands)
  in
  match operands with
  | (Waiting (_, _, false, false) as input)
    :: (Waiting
          ( {
              arg_tree = Mixfix.Leaf atom;
              arg_checker = None;
              arg_binders = [];
              arg_visibility = Term.Explicit;
              _;
            },
            domain,
            false,
            false ) as seed)
    :: (Waiting (step, Term.VPi _, false, false) :: earlier as rest)
    when has_clauses step
         && Operands.written_function atom
         && List.for_all (function Ready _ -> true | _ -> false) earlier -> (
      match (Eval.force e.core result, Eval.force e.core domain) with
      | Term.VFlex (target, _), Term.VFlex (source, _)
        when target = source && Unify.convertible e.core ctx.level result domain
        ->
          supply result
            (input :: Ready (checked seed) :: rest)
            arguments [@nontail]
      | _ -> None)
  | _ -> None

(* In [J (λ y p → …) d : (p : x ≡ y) → …], a path-valued y
   must support endpoint reduction inside the motive. Use the goal
   only when the omitted endpoint is the last argument of a path
   independent of the motive and base case. *)
let path_motive (e : Session.state) (ctx : Context.t) token expected type_
    arguments =
  let direct = function
    | Term.App
        (Term.App (Term.App (Term.App (Term.Def id, _), _), _), Term.Var 0) ->
        Session.builtin e "PATH" = Some id
        || Session.builtin e "PATHP" = Some id
    | _ -> false
  in
  match (expected, type_, arguments) with
  | ( Term.VPi (wanted, goal, _),
      Term.VPi
        ( motive,
          _,
          {
            body =
              Term.Pi (base, _, Term.Pi (hidden, _, Term.Pi (binder, proof, _)));
            env;
          } ),
      [ family; (argument : Operators.argument) ] )
    when wanted.visibility = Term.Explicit
         && motive.visibility = Term.Explicit
         && base.visibility = Term.Explicit
         && hidden.visibility = Term.Implicit
         && binder.visibility = Term.Explicit
         && (not (binder.erased || binder.irrelevant))
         && family.arg_visibility = Term.Explicit
         && has_lambda family
         && argument.arg_visibility = Term.Explicit
         && direct proof -> (
      match Session.path_type e goal with
      | Some (_, _, _, endpoint) ->
          let fresh level = { Term.operand_raw = Term.VRigid (level, []) } in
          let env =
            { Term.operand_raw = endpoint }
            :: fresh (ctx.level + 1)
            :: fresh ctx.level :: env
          in
          let path = Eval.eval e.core env proof in
          if
            (not (Term.free_in_range 1 2 proof))
            || not
                 (Term.free_in_range 0 2
                    (Eval.quote e.core (ctx.level + 2) path))
          then Session.unify e ctx token path goal
      | None -> ())
  | _ -> ()

(* A shared datatype head pins the carrier without predicting the codomain. *)
let constrain_function_domain (e : Session.state) (ctx : Context.t) token
    expected result =
  match (result, expected) with
  | Term.VPi (given, input, _), Term.VPi (wanted, expected_input, _)
    when given.Term.visibility = Term.Explicit
         && wanted.Term.visibility = Term.Explicit
         && given.irrelevant = wanted.irrelevant -> (
      match (Eval.force e.core input, Eval.force e.core expected_input) with
      | ( (Term.VDef (id, _) as input),
          (Term.VDef (expected_id, _) as expected_input) )
        when id = expected_id && Session.datatype_of e id <> None ->
          Session.unify e ctx token input expected_input
      | _ -> ())
  | _ -> ()

let rec returns_type (e : Session.state) level type_ =
  match Eval.force e.core type_ with
  | Term.VPi (_, _, closure) ->
      returns_type e (level + 1)
        (Eval.instantiate e.core closure (Term.VRigid (level, [])))
  | Term.VSort _ -> true
  | _ -> false

(* In [cong wrap (funExt (uncurry clauses))] the path family
   may mention the proof. Compare just the two independent images
   before splitting the clauses. The complete result is checked later. *)
let path_images (e : Session.state) (ctx : Context.t) expected result =
  match Eval.force e.core result with
  | Term.VPi
      ( binder,
        _,
        {
          Term.body =
            Term.App
              ( Term.App
                  ( Term.App (Term.App (Term.Def id, _), _),
                    (Term.App (Term.Var 1, _) as l) ),
                (Term.App (Term.Var 1, _) as r) );
          env;
        } )
    when binder.visibility = Term.Explicit
         && (Session.builtin e "PATHP" = Some id
            || Session.builtin e "PATH" = Some id)
         && not (Term.free_in 0 l || Term.free_in 0 r) -> (
      match Session.path_type e expected with
      | Some (_, _, x, y) ->
          let env = { Term.operand_raw = Term.VDef (Term.erased, []) } :: env in
          ignore (Unify.try_equate e.core ctx.level (Eval.eval e.core env l) x);
          ignore (Unify.try_equate e.core ctx.level (Eval.eval e.core env r) y)
      | _ -> ())
  | _ -> ()

(* In an indexed eliminator the result can fix the motive of the
   following lambda. Avoid specializing that lambda while consuming an
   explicit index which precedes the hidden family. *)
let index_before_family (e : Session.state) function_result
    (argument : Operators.argument) (closure : Term.closure) =
  match argument.arg_tree with
  | Mixfix.Leaf { form = Parse.Underscore; _ }
    when function_result && Options.cubical e.options <> `None -> (
      match closure.body with
      | Term.Pi ({ Term.visibility = Term.Implicit; _ }, Term.Pi _, _)
      | Term.Pi
          ( { Term.visibility = Term.Explicit; _ },
            _,
            Term.Pi ({ Term.visibility = Term.Implicit; _ }, Term.Pi _, _) ) ->
          true
      | _ -> false)
  | _ -> false

(* In [step _ (λ y h → …) : P n], the result can fix the index
   needed by a projection on [h]. Compare it before the lambda. *)
let indexed_lambda (e : Session.state) (closure : Term.closure)
    (argument : Operators.argument) (rest : Operators.argument list) =
  match (rest, closure.body) with
  | ( [
        {
          arg_visibility = Term.Explicit;
          arg_name = None;
          arg_binders = [];
          arg_checker = None;
          arg_tree = Mixfix.Leaf atom;
        };
      ],
      Term.Pi
        ( { visibility = Term.Explicit; erased = false; irrelevant = false; _ },
          Term.Pi ({ visibility = Term.Explicit; _ }, domain, _),
          result ) ) -> (
      Operands.written_function atom
      &&
      match (argument.arg_tree, result) with
      | ( Mixfix.Leaf { form = Parse.Underscore; _ },
          Term.App (Term.Var family, Term.Var 1) )
        when family > 1 ->
          true
      | _ -> (
          match domain with
          | Term.Var index ->
              index > 0
              && e.core.call_inference = Term.Lossy
              && e.core.faces.path >= 0
              && not (Term.free_in 0 result)
          | _ -> false))
  | _ -> false

let absurd_later arguments =
  List.exists
    (function
      | { Operators.arg_tree = Mixfix.Leaf atom; arg_checker = None; _ } ->
          Operands.absurd_function atom
      | _ -> false)
    arguments

(* In dependent composition, [(x y : A) → B x y] can fix the family
   required by [{x y : A} → B x y → …]. Checking a polymorphic consumer
   first would specialize [B] at its own hidden indices. *)
let supplies_relation (e : Session.state) (ctx : Context.t) operands producer =
  let rec relation visibility level type_ =
    match Eval.observed e.core (Eval.force e.core type_) with
    | Term.VPi (binder, _, body)
      when binder.visibility = visibility && level < ctx.level + 2 ->
        relation visibility (level + 1)
          (Eval.instantiate e.core body (Term.VRigid (level, [])))
    | Term.VPi (binder, domain, _)
      when visibility = Term.Implicit
           && binder.visibility = Term.Explicit
           && level = ctx.level + 2 ->
        relation Term.Explicit level domain
    | Term.VFlex
        ( id,
          Term.EApp { Term.operand_raw = Term.VRigid (y, []) }
          :: Term.EApp { Term.operand_raw = Term.VRigid (x, []) }
          :: _ )
      when visibility = Term.Explicit
           && level = ctx.level + 2
           && x = ctx.level
           && y = ctx.level + 1 ->
        id
    | _ -> -1
  in
  match operands with
  | Waiting
      ( { Operators.arg_tree = Mixfix.Leaf { form = Parse.Ident; _ }; _ },
        (Term.VPi ({ Term.visibility = Term.Implicit; _ }, _, _) as consumer),
        false,
        false )
    :: _ ->
      let family = relation Term.Implicit ctx.level consumer in
      family >= 0 && relation Term.Explicit ctx.level producer = family
  | _ -> false

(* In [whisker (proof p x) f], the proof is checked under an inserted
   [{z : Z}]. Instance search must wait while [Z] could be a record
   with instance fields. The independent map [f : (z : Z) → ...] and
   the result can give that binder its type before we open the proof. *)
let supplies_input (e : Session.state) (ctx : Context.t) operands producer
    argument =
  let shared hidden input =
    match (Eval.force e.core hidden, Eval.force e.core input) with
    | Term.VFlex (a, _), Term.VFlex (b, _) when a = b ->
        Unify.convertible e.core ctx.level hidden input
    | _ -> false
  in
  match (operands, producer) with
  | ( Waiting
        ( { Operators.arg_tree; arg_checker = None; arg_binders = []; _ },
          Term.VPi ({ visibility = Term.Explicit; _ }, _, _),
          false,
          false )
      :: _,
      _ )
    when Options.cubical e.options <> `None
         && (match argument.Operators.arg_tree with
            | Mixfix.Section_operand _ -> true
            | _ -> false)
         && Operands.macro_consumer e ctx arg_tree ->
      (* In [rec proof $_], the missing argument has a known type.
         It can fix the domain of rec before the macro examines its goal. *)
      true
  | ( Waiting
        ( { Operators.arg_tree; arg_checker = None; arg_binders = []; _ },
          Term.VPi ({ Term.visibility = Term.Implicit; _ }, hidden, _),
          false,
          false )
      :: _,
      Term.VPi ({ Term.visibility = Term.Explicit; _ }, input, _) ) ->
      (match arg_tree with
      | Mixfix.Leaf { form = Parse.Paren _; _ } -> true
      | _ ->
          Operands.macro_consumer e ctx arg_tree
          || Options.cubical e.options <> `None
             && Operands.clausal_operand arg_tree)
      && shared hidden input
  | ( Waiting
        ( { Operators.arg_tree; arg_binders = []; arg_checker = None; _ },
          Term.VPi ({ visibility = Term.Explicit; _ }, hidden, _),
          false,
          false )
      :: _,
      input )
    when Operands.partial_mapper e arg_tree ->
      shared hidden input
  | _ -> false

(* In a congruence the lambda takes an element of the path's
   carrier. A projection of that element can itself be a path.
   Compare at a fresh point without solving the unknown domain. *)
let supplies_domain (e : Session.state) (ctx : Context.t) domain family =
  match Eval.force e.core domain with
  | Term.VPi ({ Term.visibility = Term.Explicit; _ }, input, _) ->
      let point = Term.VRigid (ctx.level + 1, []) in
      Unify.convertible e.core (ctx.level + 2) input
        (Eval.apply e.core family point)
  | _ -> false

(* In [cong f (trans p q)] comparing [f x ≡ f y] with the goal
   can fix the endpoints needed inside [p]. Check [f] and continue
   planning through [{x y} → x ≡ y → f x ≡ f y]. *)
let congruence (e : Session.state) expected (closure : Term.closure) rest =
  let equality id = function
    | Term.App (Term.App (Term.Def head, _), _) -> head = id
    | _ -> false
  in
  match (expected, rest, closure.body) with
  | ( Term.VDef (id, _),
      [ { Operators.arg_visibility = Term.Explicit; _ } ],
      Term.Pi
        ( { visibility = Term.Implicit; _ },
          _,
          Term.Pi
            ( { visibility = Term.Implicit; _ },
              _,
              Term.Pi
                ( { visibility = Term.Explicit; _ },
                  Term.App (Term.App (input, Term.Var 1), Term.Var 0),
                  Term.App
                    ( Term.App (output, Term.App (Term.Var 3, Term.Var 2)),
                      Term.App (Term.Var 3, Term.Var 1) ) ) ) ) ) ->
      equality id input && equality id output
      && Session.builtin e "EQUALITY" = Some id
  | _ -> false

let defer_maps e ctx overloaded kind rest =
  (not overloaded)
  && (kind <> `Other
     || List.exists
          (fun argument ->
            has_lambda argument
            || Operands.operand_kind e ctx argument.Operators.arg_tree <> `Other)
          rest)

(* In [cancel a _ _ proof] and [reduce a _ proof] the result equality
   supplies the missing indices. Continue past a and each written hole. *)
let equality_indices (e : Session.state) expected (binder : Term.binder)
    argument rest =
  let hole (arg : Operators.argument) =
    match arg.arg_tree with
    | Mixfix.Leaf { form = Parse.Underscore; _ } -> true
    | _ -> false
  in
  binder.visibility = Term.Explicit
  && (not (binder.irrelevant || binder.erased))
  && (match rest with
     | [ _ ] -> hole argument
     | [ next; _ ] -> hole next
     | [ left; right; _ ] -> hole left && hole right
     | _ -> false)
  &&
  match Eval.force e.core expected with
  | Term.VDef (id, _) -> Session.builtin e "EQUALITY" = Some id
  | _ -> false

let independent_path (e : Session.state) (ctx : Context.t) binder domain
    (closure : Term.closure) input =
  let path =
    Eval.eval e.core
      ({ Term.operand_raw = Term.VRigid (ctx.level, []) } :: closure.env)
      input
  in
  match Session.path_type e path with
  | Some (_, line, _, _) ->
      (returns_type e ctx.level domain || supplies_domain e ctx domain line)
      && not
           (Term.free_in 0 input
           && Session.mentions e
                (Session.bind e ctx "" binder domain)
                ctx.level path)
  | None -> false

(* The proof in [subst (λ f → f _ _ r) eq p] or [cong (λ f → f x) eq]
   can reveal hidden parameters before the first written argument. *)
let equality_motive (e : Session.state) (ctx : Context.t) expected domain
    closure family proof =
  let fresh slot operand =
    match Eval.force e.core (Eval.force_operand e.core operand) with
    | Term.VRigid (level, []) -> level = slot
    | _ -> false
  in
  let rec endpoints slot value =
    match Eval.force e.core value with
    | Term.VPi
        ( {
            visibility = Term.Implicit;
            irrelevant = false;
            erased = false;
            tactic = None;
            _;
          },
          _,
          body )
      when slot < ctx.level + 3 ->
        endpoints (slot + 1)
          (Eval.instantiate e.core body (Term.VRigid (slot, [])))
    | Term.VPi
        ( { visibility = Term.Explicit; irrelevant = false; erased = false; _ },
          input,
          _ )
      when slot = ctx.level + 3 -> (
        match Eval.force e.core input with
        | Term.VDef (id, Term.EApp y :: Term.EApp x :: _) ->
            Session.builtin e "EQUALITY" = Some id
            && fresh (slot - 2) x
            && fresh (slot - 1) y
        | _ -> false)
    | _ -> false
  in
  has_lambda family
  && Operands.needs_hidden_domain ~partial:true e family.arg_tree domain
  && (not (has_lambda proof))
  && operand proof
  && (not (Operands.macro_operand e ctx proof))
  && (returns_type e ctx.level domain || congruence e expected closure [ proof ])
  && endpoints (ctx.level + 1)
       (Eval.instantiate e.core closure (Term.VRigid (ctx.level, [])))

let transport (e : Session.state) ctx token domain closure family proof
    (checked @ local) =
  let origin = Operators.tree_token e family.Operators.arg_tree in
  let placeholder = Session.eval e ctx (Metas.typed_meta e ctx origin domain) in
  let endpoint type_ =
    match Eval.force e.core type_ with
    | Term.VPi (binder, input, body) when binder.visibility = Term.Implicit ->
        Term.set_origin e.core token;
        let arg = Metas.omitted_meta e ctx token binder body input in
        (arg, Eval.instantiate e.core body (Session.eval e ctx arg))
    | _ -> raise (Term.Internal "missing equality endpoint")
  in
  let x, next = endpoint (Eval.instantiate e.core closure placeholder) in
  let y, next = endpoint next in
  match Eval.force e.core next with
  | Term.VPi (binder, input, body) when binder.visibility = Term.Explicit ->
      let q = checked (Waiting (proof, input, false, false)) in
      let motive = checked (Constrained (family, domain, placeholder)) in
      let result = Eval.instantiate e.core body (Session.eval e ctx q) in
      (motive, x, y, q, result)
  | _ -> raise (Term.Internal "missing equality argument")
