(* The expression rules call each other through one immutable set of
   functions. It carries no session or per-expression state. *)
type checker = {
  check : Session.state -> Session.ctx -> Parse.expr -> Term.value -> Term.term
  @@ portable;
  infer :
    ?defer_constructor:bool ->
    Session.state ->
    Session.ctx ->
    Parse.expr ->
    Term.term * Term.value
  @@ portable;
  check_tree :
    ?as_operand:bool ->
    Session.state ->
    Session.ctx ->
    Parse.expr Mixfix.tree ->
    Term.value ->
    Term.term
  @@ portable;
  infer_tree :
    ?defer_constructor:bool ->
    Session.state ->
    Session.ctx ->
    Parse.expr Mixfix.tree ->
    Term.term * Term.value
  @@ portable;
  check_argument :
    Session.state ->
    Session.ctx ->
    Operators.argument ->
    Term.value ->
    Term.term
  @@ portable;
  apply_arguments :
    Session.state ->
    Session.ctx ->
    int ->
    Term.term ->
    Term.value ->
    Operators.argument list ->
    Term.term * Term.value
  @@ portable;
  check_record_member :
    Session.state ->
    Session.ctx ->
    int ->
    Session.entity ->
    Term.value ->
    Term.term
  @@ portable;
}

(* A binary relation applied to two distinct hidden variables is a pattern.
   Keep those variables rigid when checking a named operand against it.
   Ordinary implicit insertion still handles unary families, which can
   specialize the operand at an index determined by a later argument. *)
let relation_on_hidden_variables e ctx expected =
  let rec inspect level type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (binder, _, closure) when binder.visibility = Term.Implicit ->
        inspect (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | Term.VPi (binder, domain, _) when binder.visibility = Term.Explicit -> (
        match Eval.observed e.core (Eval.force e.core domain) with
        | Term.VFlex
            ( _,
              Term.EApp { Term.operand_raw = Term.VRigid (right, []) }
              :: Term.EApp { Term.operand_raw = Term.VRigid (left, []) }
              :: _ ) ->
            left >= ctx.Context.level && right >= ctx.level && left <> right
        | _ -> false)
    | _ -> false
  in
  inspect ctx.level expected

(* A bare proof with an empty hidden domain can use the binder introduced
   by the check itself. Keep ordinary type inference first, so an operand
   whose type would still constrain an unknown family does not commit it. *)
type empty_implicit = {
  actual : Term.value;
  expected : Term.value;
  value : Term.value;
  level : int;
}

let empty_witness_parameter e level actual expected =
  let core = e.Session.core in
  let neutral value =
    match Eval.force core value with
    | Term.VDef (head, arguments) | Term.VBlocked (head, arguments, _) ->
        Some (head, arguments)
    | _ -> None
  in
  let rec shared left right =
    match (left, right) with
    | Term.EApp left :: left_rest, Term.EApp right :: right_rest ->
        Term.tick core;
        let left = Eval.force_operand core left in
        let term = Eval.quote core (level + 1) left in
        Term.free_in 0 term
        && (not (Session.term_has_meta e term))
        && Unify.convertible core (level + 1) left
             (Eval.force_operand core right)
        || shared left_rest right_rest
    | _ -> false
  in
  match (Eval.force core actual, Eval.force core expected) with
  | ( Term.VPi (_, actual_input, actual_output),
      Term.VPi (_, expected_input, expected_output) )
    when Unify.convertible core level actual_input expected_input -> (
      let variable = Term.VRigid (level, []) in
      match
        ( neutral (Eval.instantiate core actual_output variable),
          neutral (Eval.instantiate core expected_output variable) )
      with
      | Some (actual_head, left), Some (expected_head, right)
        when actual_head = expected_head ->
          shared left right
      | _ -> false)
  | _ -> false

let complete_empty_implicit e { actual; expected; value; level } =
  if
    Unify.convertible e.Session.core level actual expected
    || empty_witness_parameter e level actual expected
       && Unify.try_equate e.core level actual expected
  then
    ignore (Unify.try_equate e.core (level + 1) value (Term.VRigid (level, [])))

let empty_implicit e ctx inner ~expected ~first_meta atom argument =
  match Eval.force e.Session.core (Session.eval e inner argument) with
  | Term.VFlex (meta, _) as value when meta >= first_meta -> (
      match Heads.head_of_atom e ctx atom with
      | Some (Heads.Head_term (_, actual)) -> (
          match Eval.force e.core actual with
          | Term.VPi ({ Term.visibility = Term.Implicit; _ }, domain, _) -> (
              match Eval.force e.core domain with
              | Term.VDef (data, _) -> (
                  match Session.datatype_of e data with
                  | Some info
                    when info.Term.indices > 0 || info.constructors = [||] -> (
                      match
                        Indices.cases_of_type e ctx ~flexible:ctx.Context.level
                          domain
                      with
                      | Some (_, cases)
                        when Array.for_all
                               (function
                                 | _, _, Indices.Excluded -> true | _ -> false)
                               cases ->
                          Some { actual; expected; value; level = ctx.level }
                      | _ -> None)
                  | _ -> None)
              | _ -> None)
          | _ -> None)
      | _ -> None)
  | _ -> None

let empty_implicit_operand (e : Session.state) ctx
    (operand : Operators.argument) expected ~first_meta checked =
  let rec bare_name (atom : Parse.expr) =
    match atom.form with
    | Parse.Ident -> Some atom
    | Parse.Paren inner ->
        Term.tick e.core;
        bare_name inner
    | _ -> None
  in
  match (checked, operand) with
  | ( Term.Lam
        (({ visibility = Term.Implicit; _ } as binder), Term.App (_, argument)),
      { arg_tree = Mixfix.Leaf atom; arg_binders = []; arg_checker = None; _ } )
    -> (
      match (bare_name atom, Eval.force e.core expected) with
      | Some atom, Term.VPi (_, domain, _) ->
          let inner = Context.bind e.core ctx "" binder domain in
          empty_implicit e ctx inner ~expected ~first_meta atom argument
      | _ -> None)
  | _ -> None

(* A polymorphic proof may take a level and a carrier before the
   relation's indices. Insert only the surplus parameters so that the
   indices are still rigid when we compare the two relations. *)
let specialize_relation e ctx token term type_ expected =
  let rec open_hidden level type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi ({ Term.visibility = Term.Implicit; _ }, _, body) ->
        Term.tick e.core;
        open_hidden (level + 1)
          (Eval.instantiate e.core body (Term.VRigid (level, [])))
    | result -> #(level, result)
  in
  (* [fold sym convert] needs the relation supplied by [convert].
     Only specialize a proof with successive premises [R x y] and
     [R y z] on three distinct hidden indices. *)
  let #(level, premises) = open_hidden ctx.Context.level expected in
  let follows relation x y body =
    match
      Eval.force e.core (Eval.instantiate e.core body (Term.VRigid (level, [])))
    with
    | Term.VPi ({ Term.visibility = Term.Explicit; _ }, second, _) -> (
        match Eval.observed e.core (Eval.force e.core second) with
        | Term.VFlex
            ( other,
              Term.EApp { Term.operand_raw = Term.VRigid (z, []) }
              :: Term.EApp { Term.operand_raw = Term.VRigid (middle, []) }
              :: _ ) ->
            relation = other && y = middle && z >= ctx.level && z < level
            && z <> x && z <> y
        | _ -> false)
    | _ -> false
  in
  let extra =
    match premises with
    | Term.VPi ({ Term.visibility = Term.Explicit; _ }, first, body) -> (
        match Eval.observed e.core (Eval.force e.core first) with
        | Term.VFlex
            ( relation,
              Term.EApp { Term.operand_raw = Term.VRigid (y, []) }
              :: Term.EApp { Term.operand_raw = Term.VRigid (x, []) }
              :: _ )
          when follows relation x y body ->
            let #(stop, _) = open_hidden ctx.level type_ in
            stop - level
        | _ -> 0)
    | _ -> 0
  in
  if extra <= 0 then None
  else
    let arguments = ref [] in
    let rec insert n type_ =
      if n = 0 then Unify.equate e.core ctx.level type_ expected
      else
        match Eval.force e.core type_ with
        | Term.VPi
            ( {
                Term.visibility = Term.Implicit;
                irrelevant = false;
                erased = false;
                tactic = None;
                _;
              },
              domain,
              body ) ->
            let arg = Metas.fresh_argument e ctx in
            let value = Session.eval e ctx arg in
            arguments := (arg, value, domain) :: !arguments;
            insert (n - 1) (Eval.instantiate e.core body value)
        | _ -> raise Term.Mismatch
    in
    (* Only core assignments are trailed. Register the ordinary type and
       quantity obligations after the comparison commits. *)
    match
      Unify.trial ~commit:true e.core (fun () ->
          Term.set_origin e.core token;
          insert extra type_)
    with
    | Unify.Different | Unify.Waits -> None
    | Unify.Fits ->
        let apply term (arg, value, domain) =
          Metas.expect_meta_type e ctx token value domain;
          Term.App (term, arg)
        in
        Some (List.fold_left apply term (List.rev !arguments))

let do_match_name e ctx token name =
  name <> "_"
  && Context.lookup ctx name < 0
  &&
  match Scope.find e.Session.scope name with
  | Some entry -> (
      match Session.pattern_entity e token (Some entry.entity) with
      | Some (Session.Constructors _ | Session.Synonym _) -> true
      | _ -> false)
  | None -> false

(* Resolve ambiguous bare names in the scope of the whole block, before
   any continuation introduces variables or opens another module. *)
let do_statements e ctx (origin : Parse.expr) statements result =
  let bind = ref (match result with Parse.Do_absurd _ -> true | _ -> false)
  and sequence = ref false in
  List.iter
    (function
      | Parse.Do_then _ -> sequence := true
      | Parse.Do_let _ -> ()
      | Parse.Do_match _ | Parse.Do_bind _ -> bind := true)
    statements;
  let require used name =
    if
      !used
      && Context.lookup ctx name < 0
      && Scope.find e.Session.scope name = None
    then Session.fail e origin.first ("not in scope for do notation: " ^ name)
  in
  require bind "_>>=_";
  require sequence "_>>_";
  List.map
    (function
      | Parse.Do_bind { name; arrow; value }
        when do_match_name e ctx name (Operators.binder_spelling e name) ->
          let pattern = { Parse.first = name; last = name; form = Ident } in
          Parse.Do_match { pattern; arrow; value; alternatives = [] }
      | statement -> statement)
    statements

(* The parser shares the annotation across all names in one typed group.
   Its free names are resolved before any member of the group is bound. *)
let share_annotation annotation value = function
  | (_, _, _, Some next, _, _, _, _) :: _ when annotation == next ->
      Some (annotation, value)
  | _ -> None

(* A term a metaprogram generated, checked by the checker it registered. *)
let generated e key ctx expected =
  match Session.Generated.find_opt key e.Session.generated with
  | Some (Session.Generated_term check) -> check ctx expected
  | Some (Session.Generated_pattern _) | None ->
      raise (Term.Internal "a generated term outside its declaration")

(* The domain of an absurd lambda can have a known head but open indices.
   A later argument of an enclosing application may determine emptiness. *)
let waits_for_empty_domain e ctx visibility expected =
  let rec inspect level type_ =
    match Eval.force e.Session.core type_ with
    | Term.VFlex _ -> true
    | Term.VPi (binder, domain, _) when binder.visibility = visibility ->
        Session.term_has_meta e (Eval.quote e.core level domain)
    | Term.VPi (binder, _, closure) when binder.visibility <> Term.Explicit ->
        Term.tick e.core;
        inspect (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | _ -> false
  in
  inspect ctx.Context.level expected

(* In a local family such as [λ i → P (p i)], a later use of p
   can still decide whether it is a path or a function. Wait only
   for a direct application of a local to this interval binder. *)
let rec pending_interval_argument e ctx name (arg : Parse.expr) =
  match arg.form with
  | Parse.Paren inner ->
      Term.tick e.Session.core;
      pending_interval_argument e ctx name inner
  | Parse.Raw_app
      [
        ({ form = Parse.Ident; _ } as fn); ({ form = Parse.Ident; _ } as point);
      ]
    when fn.first = fn.last && point.first = point.last
         && String.equal (Session.text e point.first) name -> (
      let spelling = Session.text e fn.first in
      let index = Context.lookup ctx spelling in
      index >= 0
      && (not (String.equal spelling name))
      &&
      match Eval.force e.core (List.nth ctx.Context.types index) with
      | Term.VFlex _ -> true
      | _ -> false)
  | _ -> false

(* A lambda's parameter can contribute instance fields even when
   unnamed. Let its domain settle before an overloaded numeral
   decides whether the next argument can be applied. *)
let uses_numeral e (body : Parse.expr) =
  let rec search i =
    Term.tick e.Session.core;
    i <= body.last
    &&
    match Lex.kind e.tokens i with
    | Lex.Decimal | Lex.Natural -> true
    | _ -> search (i + 1)
  in
  Session.literal_converter e Interface.From_nat >= 0 && search body.first

(* Grouping an application must not make its numeral instance run
   before the lambda binder has a known type. *)
let rec numeral_application e (body : Parse.expr) =
  match body.form with
  | Parse.Paren inner ->
      Term.tick e.Session.core;
      numeral_application e inner
  | Parse.Raw_app _ -> uses_numeral e body
  | _ -> false

(* A later use can decide whether [h] is a square or a function.
   Look for [h i j] or [h j i] at the head of the body, or as a
   parenthesised operand. In [g h i j] the arguments belong to g. *)
let pending_square e ctx i j args =
  let i = Session.text e i and j = Session.text e j in
  let candidate (fn : Parse.expr) (x : Parse.expr) (y : Parse.expr) =
    match (fn.form, x.form, y.form) with
    | Parse.Ident, Parse.Ident, Parse.Ident
      when fn.first = fn.last && x.first = x.last && y.first = y.last -> (
        let a = Session.text e x.first and b = Session.text e y.first in
        ((String.equal a i && String.equal b j)
        || (String.equal a j && String.equal b i))
        &&
        let name = Session.text e fn.first in
        (not (String.equal name i || String.equal name j))
        &&
        let index = Context.lookup ctx name in
        index >= 0
        &&
        match Eval.force e.Session.core (List.nth ctx.Context.types index) with
        | Term.VFlex _ -> true
        | _ -> false)
    | _ -> false
  in
  let operand (arg : Parse.expr) =
    Term.tick e.core;
    match arg.form with
    | Parse.Paren { form = Parse.Raw_app [ fn; x; y ]; _ } -> candidate fn x y
    | _ -> false
  in
  (not (String.equal i j || String.equal i "_" || String.equal j "_"))
  && ((match args with fn :: x :: y :: _ -> candidate fn x y | _ -> false)
     || List.exists operand args)

(* In [λ x ((a , b) , c) → …], the first component of the outer pair
   can be a projection of a still unknown package. Its type determines
   which constructor the inner pattern denotes. A later argument or the
   result can supply that package before we split. *)
let projected_carrier (e : Session.state) type_ =
  match Eval.force e.core type_ with
  | Term.VPi ({ Term.visibility = Term.Explicit; _ }, domain, _) -> (
      match Eval.force e.core domain with
      | Term.VDef (sigma, [ _; Term.EApp carrier; _; _ ])
        when Session.builtin e "SIGMA" = Some sigma -> (
          let carrier = Eval.force_operand e.core carrier in
          match Eval.force e.core carrier with
          | Term.VFlex (_, Term.EProj _ :: _) -> true
          | _ -> false)
      | _ -> false)
  | _ -> false

let pointwise_path_or_pair (e : Session.state) (ctx : Context.t) codomain =
  let point = Term.VRigid (ctx.level, []) in
  let result = Eval.instantiate e.core codomain point in
  Option.is_some (Session.path_type e result)
  ||
  match Eval.force e.core result with
  | Term.VDef (id, _) -> Session.builtin e "SIGMA" = Some id
  | _ -> false

(* Instance lookup in [f #_] or [_# x] can require the binder's type.
   In [pure (_# x)] even the function type can be unknown until a
   later argument fixes the input of the surrounding application. *)
let waits_for_section ~leading (e : Session.state) expected =
  match Eval.force e.core expected with
  | Term.VFlex _ -> leading
  | Term.VPi ({ visibility = Term.Explicit; _ }, domain, _) -> (
      match Eval.force e.core domain with Term.VFlex _ -> true | _ -> false)
  | _ -> false

(* In [use (λ x (mk y) → y) r], r can supply the second domain.
   A record with a pattern directive need not have eta, so its
   constructor alone cannot determine the scrutinee. *)
let waits_for_second_binder (e : Session.state) ctx (expr : Parse.expr) expected
    =
  match expr.form with
  | Parse.Lambda
      ( [
          {
            visibility = Explicit;
            names = [ _ ];
            type_ = None;
            pattern = None;
            _;
          };
          ({ type_ = None; _ } as second);
        ],
        _ )
    when second.visibility = Implicit
         || (second.visibility = Explicit && Option.is_some second.pattern) -> (
      match Eval.force e.core expected with
      | Term.VPi ({ visibility = Term.Explicit; _ }, first, body) ->
          let next =
            Eval.instantiate e.core body (Term.VRigid (ctx.Context.level, []))
          in
          if second.visibility = Implicit then
            (* In [cong (λ f {x} → f x) p], p can determine whether
               f accepts its argument at quantity zero. *)
            match Eval.force e.core next with
            | Term.VPi ({ visibility = Term.Implicit; erased = true; _ }, _, _)
              -> (
                match Eval.force e.core first with
                | Term.VFlex _ -> true
                | _ -> false)
            | _ -> false
          else
            waits_for_section ~leading:true e next
            || (Options.cubical e.options <> `None && projected_carrier e next)
      | _ -> false)
  | _ ->
      Binders.waits_for_record_pattern e ctx expr expected
      || e.defer_local_types && e.shadowing
         && Heads.waits_for_local_callback e ctx expr expected

(* In a family [λ p → PathP (λ i → P (p i)) x y], the type of p
   determines whether [p i] computes at the endpoints. A later path
   argument can supply it. Do not delay ordinary record families whose
   result is needed to split the following arguments. *)
let waits_for_lambda_domain (e : Session.state) ctx (expr : Parse.expr) expected
    =
  match expr.form with
  | Parse.Lambda
      ([ { visibility = Explicit; type_ = None; pattern = Some _; _ } ], _) ->
      projected_carrier e expected
  | Parse.Lambda
      ( [
          {
            visibility = Explicit;
            names = [ i ];
            type_ = None;
            pattern = None;
            _;
          };
          {
            visibility = Explicit;
            names = [ j ];
            type_ = None;
            pattern = None;
            _;
          };
        ],
        { form = Parse.Raw_app args; _ } )
    when pending_square e ctx i j args -> (
      match Eval.force e.core expected with
      | Term.VPi ({ Term.visibility = Term.Explicit; _ }, domain, _) -> (
          match Eval.force e.core domain with
          | Term.VDef (id, []) -> Session.builtin e "INTERVAL" = Some id
          | _ -> false)
      | t -> Option.is_some (Session.path_type e t))
  | Parse.Lambda
      ( [
          {
            visibility = Explicit;
            names = [ _ ];
            type_ = None;
            pattern = None;
            _;
          };
        ],
        ({ form = Parse.Raw_app _ | Parse.Paren _; _ } as body) )
    when match Eval.force e.core expected with
         | Term.VPi ({ Term.visibility = Term.Explicit; _ }, domain, codomain)
           -> (
             match Eval.force e.core domain with
             | Term.VFlex _ -> (
                 numeral_application e body
                 ||
                 (* In a pointwise proof, this binder may supply
                    instance fields. A later operand can determine its
                    domain before the body needs to search for them. *)
                 match body.form with
                 | Parse.Raw_app _ -> pointwise_path_or_pair e ctx codomain
                 | _ -> false)
             | _ -> false)
         | _ -> false ->
      true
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
        ({
           form = Parse.Raw_app (({ form = Parse.Ident; _ } as head) :: args);
           _;
         } as body) ) -> (
      match Eval.force e.core expected with
      | Term.VPi
          ( { Term.visibility = Term.Explicit; _ },
            domain,
            { Term.body = Term.Sort _; _ } ) -> (
          match Eval.force e.core domain with
          | Term.VFlex _ -> (
              let spelling = Session.text e head.first in
              Context.lookup ctx spelling < 0
              && (not (String.equal spelling (Session.text e name)))
              &&
              match Session.find_entity e head with
              | Some (Session.Global { id; _ }) ->
                  Session.builtin e "PATHP" = Some id
              | _ -> false)
          | Term.VDef (id, [])
            when e.defer_local_types && Session.builtin e "INTERVAL" = Some id
            ->
              List.exists
                (pending_interval_argument e ctx (Session.text e name))
                args
          | _ -> false)
      | type_ when Option.is_some (Session.path_type e type_) ->
          let pending = pending_interval_argument e ctx (Session.text e name) in
          pending body || List.exists pending args
      | _ -> false)
  | _ -> false

(* A function can act on either a point or a path. The instances
   can agree on the next binder even when overlap resolution would
   discard the path action before seeing the argument. *)
let local_function_action (e : Session.state) ctx term argument =
  argument.Operators.arg_visibility = Term.Explicit
  && argument.arg_name = None
  && e.instance_obligations <> []
  && Options.cubical e.options <> `None
  &&
  match term with
  | Term.App (_, Term.Var index) -> (
      Term.charge e.core (index + 1);
      match Eval.force e.core (List.nth ctx.Context.types index) with
      | Term.VPi ({ visibility = Term.Explicit; _ }, _, _) -> true
      | _ -> false)
  | Term.App (_, subject) ->
      (* Look past inferred parameters on projections and constructors. *)
      let rec known = function
        | Term.App (fn, _) ->
            Term.tick e.core;
            known fn
        | Term.Con _ -> true
        | Term.Def id when id >= 0 ->
            Option.is_some (Session.projection_site e id)
        | _ -> false
      in
      known subject
  | _ -> false

(* A reversed path can supply the function acted on here. Once
   instance search has selected the reversal, a postponed equation
   can determine the path family and hence the next action binder. *)
let retry_path_action (e : Session.state) term blocker =
  let rec path_head remaining = function
    | Term.Def id when remaining = 0 -> Session.builtin e "PATHAPPLY" = Some id
    | Term.App (fn, _) when remaining > 0 -> path_head (remaining - 1) fn
    | _ -> false
  in
  e.instance_obligations <> []
  && Options.cubical e.options <> `None
  && Term.postponed e.core <> []
  &&
  match term with
  | Term.App (_, subject) when path_head 6 subject ->
      let solved = Term.solved_count e.core in
      Metas.retry_equations e;
      Term.solved_count e.core <> solved
      && (Term.meta_solved e.core blocker
         || Instances.resolve_index e term blocker)
  | _ -> false

(* An equality proof can fix overloaded constructors in a transport
   motive. Only retry before a family argument [P x] in [P x → Q y].
   In an equality chain the next proof can still constrain the endpoints. *)
let retry_operands (e : Session.state) solved domain (closure : Term.closure) =
  if e.constructor_obligations <> [] && Term.solved_count e.core <> solved then
    match closure.body with
    | Term.Pi
        (_, Term.App (Term.Var _, Term.Var _), Term.App (Term.Var _, Term.Var _))
      when match Eval.force e.core domain with
           | Term.VDef (id, _) -> Session.builtin e "EQUALITY" = Some id
           | _ -> false ->
        ignore (Metas.settle_constructors e)
    | _ -> ()
