(* The expression rules call each other through one immutable set of
   functions. It carries no session or per-expression state. *)
type checker = {
  check : Session.state -> Session.ctx -> Parse.expr -> Core.value -> Core.term
  @@ portable;
  infer :
    ?defer_constructor:bool ->
    Session.state ->
    Session.ctx ->
    Parse.expr ->
    Core.term * Core.value
  @@ portable;
  check_tree :
    ?as_operand:bool ->
    Session.state ->
    Session.ctx ->
    Parse.expr Mixfix.tree ->
    Core.value ->
    Core.term
  @@ portable;
  infer_tree :
    ?defer_constructor:bool ->
    Session.state ->
    Session.ctx ->
    Parse.expr Mixfix.tree ->
    Core.term * Core.value
  @@ portable;
  check_argument :
    Session.state ->
    Session.ctx ->
    Operators.argument ->
    Core.value ->
    Core.term
  @@ portable;
  apply_arguments :
    Session.state ->
    Session.ctx ->
    int ->
    Core.term ->
    Core.value ->
    Operators.argument list ->
    Core.term * Core.value
  @@ portable;
  check_record_member :
    Session.state ->
    Session.ctx ->
    int ->
    Session.entity ->
    Core.value ->
    Core.term
  @@ portable;
}

(* A binary relation applied to two distinct hidden variables is a pattern.
   Keep those variables rigid when checking a named operand against it.
   Ordinary implicit insertion still handles unary families, which can
   specialize the operand at an index determined by a later argument. *)
let relation_on_hidden_variables e ctx expected =
  let rec inspect level type_ =
    match Core.force e.Session.core type_ with
    | Core.VPi (binder, _, closure) when binder.Core.visibility = Core.Implicit
      ->
        inspect (level + 1)
          (Core.instantiate e.core closure (Core.VRigid (level, [])))
    | Core.VPi (binder, domain, _) when binder.Core.visibility = Core.Explicit
      -> (
        match Core.observed e.core (Core.force e.core domain) with
        | Core.VFlex
            ( _,
              Core.EApp { Core.operand_raw = Core.VRigid (right, []) }
              :: Core.EApp { Core.operand_raw = Core.VRigid (left, []) }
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
  actual : Core.value;
  expected : Core.value;
  value : Core.value;
  level : int;
}

let empty_witness_parameter e level actual expected =
  let core = e.Session.core in
  let neutral value =
    match Core.force core value with
    | Core.VDef (head, arguments) | Core.VBlocked (head, arguments, _) ->
        Some (head, arguments)
    | _ -> None
  in
  let rec shared left right =
    match (left, right) with
    | Core.EApp left :: left_rest, Core.EApp right :: right_rest ->
        Core.tick core;
        let left = Core.force_operand core left in
        let term = Core.quote core (level + 1) left in
        Core.free_in 0 term
        && (not (Session.term_has_meta e term))
        && Core.convertible core (level + 1) left
             (Core.force_operand core right)
        || shared left_rest right_rest
    | _ -> false
  in
  match (Core.force core actual, Core.force core expected) with
  | ( Core.VPi (_, actual_input, actual_output),
      Core.VPi (_, expected_input, expected_output) )
    when Core.convertible core level actual_input expected_input -> (
      let variable = Core.VRigid (level, []) in
      match
        ( neutral (Core.instantiate core actual_output variable),
          neutral (Core.instantiate core expected_output variable) )
      with
      | Some (actual_head, left), Some (expected_head, right)
        when actual_head = expected_head ->
          shared left right
      | _ -> false)
  | _ -> false

let complete_empty_implicit e { actual; expected; value; level } =
  if
    Core.convertible e.Session.core level actual expected
    || empty_witness_parameter e level actual expected
       && Core.try_equate e.core level actual expected
  then
    ignore (Core.try_equate e.core (level + 1) value (Core.VRigid (level, [])))

let empty_implicit e ctx inner ~expected ~first_meta atom argument =
  match Core.force e.Session.core (Session.eval e inner argument) with
  | Core.VFlex (meta, _) as value when meta >= first_meta -> (
      match Heads.head_of_atom e ctx atom with
      | Some (Heads.Head_term (_, actual)) -> (
          match Core.force e.core actual with
          | Core.VPi ({ Core.visibility = Core.Implicit; _ }, domain, _) -> (
              match Core.force e.core domain with
              | Core.VDef (data, _) -> (
                  match Session.datatype_of e data with
                  | Some info
                    when info.Core.indices > 0 || info.constructors = [||] -> (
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

let empty_implicit_operand e ctx (operand : Operators.argument) expected
    ~first_meta checked =
  let rec bare_name (atom : Parse.expr) =
    match atom.form with
    | Parse.Ident -> Some atom
    | Parse.Paren inner ->
        Core.tick e.Session.core;
        bare_name inner
    | _ -> None
  in
  match (checked, operand) with
  | ( Core.Lam
        (({ visibility = Core.Implicit; _ } as binder), Core.App (_, argument)),
      { arg_tree = Mixfix.Leaf atom; arg_binders = []; arg_checker = None; _ } )
    -> (
      match (bare_name atom, Core.force e.Session.core expected) with
      | Some atom, Core.VPi (_, domain, _) ->
          let inner = Context.bind e.core ctx "" binder domain in
          empty_implicit e ctx inner ~expected ~first_meta atom argument
      | _ -> None)
  | _ -> None

(* A polymorphic proof may take a level and a carrier before the
   relation's indices. Insert only the surplus parameters so that the
   indices are still rigid when we compare the two relations. *)
let specialize_relation e ctx token term type_ expected =
  let rec open_hidden level type_ =
    match Core.force e.Session.core type_ with
    | Core.VPi ({ Core.visibility = Core.Implicit; _ }, _, body) ->
        Core.tick e.core;
        open_hidden (level + 1)
          (Core.instantiate e.core body (Core.VRigid (level, [])))
    | result -> #(level, result)
  in
  (* [fold sym convert] needs the relation supplied by [convert].
     Only specialize a proof with successive premises [R x y] and
     [R y z] on three distinct hidden indices. *)
  let #(level, premises) = open_hidden ctx.Context.level expected in
  let follows relation x y body =
    match
      Core.force e.core (Core.instantiate e.core body (Core.VRigid (level, [])))
    with
    | Core.VPi ({ Core.visibility = Core.Explicit; _ }, second, _) -> (
        match Core.observed e.core (Core.force e.core second) with
        | Core.VFlex
            ( other,
              Core.EApp { Core.operand_raw = Core.VRigid (z, []) }
              :: Core.EApp { Core.operand_raw = Core.VRigid (middle, []) }
              :: _ ) ->
            relation = other && y = middle && z >= ctx.level && z < level
            && z <> x && z <> y
        | _ -> false)
    | _ -> false
  in
  let extra =
    match premises with
    | Core.VPi ({ Core.visibility = Core.Explicit; _ }, first, body) -> (
        match Core.observed e.core (Core.force e.core first) with
        | Core.VFlex
            ( relation,
              Core.EApp { Core.operand_raw = Core.VRigid (y, []) }
              :: Core.EApp { Core.operand_raw = Core.VRigid (x, []) }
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
      if n = 0 then Core.equate e.core ctx.level type_ expected
      else
        match Core.force e.core type_ with
        | Core.VPi
            ( {
                Core.visibility = Core.Implicit;
                Core.irrelevant = false;
                Core.erased = false;
                Core.tactic = None;
                _;
              },
              domain,
              body ) ->
            let arg = Metas.fresh_argument e ctx in
            let value = Session.eval e ctx arg in
            arguments := (arg, value, domain) :: !arguments;
            insert (n - 1) (Core.instantiate e.core body value)
        | _ -> raise Core.Mismatch
    in
    (* Only core assignments are trailed. Register the ordinary type and
       quantity obligations after the comparison commits. *)
    match
      Core.trial ~commit:true e.core (fun () ->
          Core.set_origin e.core token;
          insert extra type_)
    with
    | Core.Different | Core.Waits -> None
    | Core.Fits ->
        let apply term (arg, value, domain) =
          Metas.expect_meta_type e ctx token value domain;
          Core.App (term, arg)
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
      raise (Core.Internal "a generated term outside its declaration")

(* The domain of an absurd lambda can have a known head but open indices.
   A later argument of an enclosing application may determine emptiness. *)
let waits_for_empty_domain e ctx visibility expected =
  let rec inspect level type_ =
    match Core.force e.Session.core type_ with
    | Core.VFlex _ -> true
    | Core.VPi (binder, domain, _) when binder.Core.visibility = visibility ->
        Session.term_has_meta e (Core.quote e.core level domain)
    | Core.VPi (binder, _, closure) when binder.Core.visibility <> Core.Explicit
      ->
        Core.tick e.core;
        inspect (level + 1)
          (Core.instantiate e.core closure (Core.VRigid (level, [])))
    | _ -> false
  in
  inspect ctx.Context.level expected

(* In a local family such as [λ i → P (p i)], a later use of p
   can still decide whether it is a path or a function. Wait only
   for a direct application of a local to this interval binder. *)
let rec pending_interval_argument e ctx name (arg : Parse.expr) =
  match arg.form with
  | Parse.Paren inner ->
      Core.tick e.Session.core;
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
      match Core.force e.core (List.nth ctx.Context.types index) with
      | Core.VFlex _ -> true
      | _ -> false)
  | _ -> false

(* A lambda's parameter can contribute instance fields even when
   unnamed. Let its domain settle before an overloaded numeral
   decides whether the next argument can be applied. *)
let uses_numeral e (body : Parse.expr) =
  let rec search i =
    Core.tick e.Session.core;
    i <= body.last
    &&
    match Lex.kind e.tokens i with
    | Lex.Decimal | Lex.Natural -> true
    | _ -> search (i + 1)
  in
  Session.literal_converter e Interface.From_nat >= 0 && search body.first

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
        match Core.force e.Session.core (List.nth ctx.Context.types index) with
        | Core.VFlex _ -> true
        | _ -> false)
    | _ -> false
  in
  let operand (arg : Parse.expr) =
    Core.tick e.core;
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
let projected_carrier e type_ =
  match Core.force e.Session.core type_ with
  | Core.VPi ({ Core.visibility = Core.Explicit; _ }, domain, _) -> (
      match Core.force e.core domain with
      | Core.VDef (sigma, [ _; Core.EApp carrier; _; _ ])
        when Session.builtin e "SIGMA" = Some sigma -> (
          let carrier = Core.force_operand e.Session.core carrier in
          match Core.force e.core carrier with
          | Core.VFlex (_, Core.EProj _ :: _) -> true
          | _ -> false)
      | _ -> false)
  | _ -> false

(* In a family [λ p → PathP (λ i → P (p i)) x y], the type of p
   determines whether [p i] computes at the endpoints. A later path
   argument can supply it. Do not delay ordinary record families whose
   result is needed to split the following arguments. *)
let waits_for_lambda_domain e ctx (expr : Parse.expr) expected =
  match expr.form with
  | Parse.Lambda
      ([ { visibility = Explicit; type_ = None; pattern = Some _; _ } ], _) ->
      projected_carrier e expected
  | Parse.Lambda
      ( [
          {
            visibility = Explicit;
            names = [ _ ];
            type_ = None;
            pattern = None;
            _;
          };
          { visibility = Explicit; type_ = None; pattern = Some _; _ };
        ],
        _ ) -> (
      match Core.force e.Session.core expected with
      | Core.VPi ({ Core.visibility = Core.Explicit; _ }, _, codomain) ->
          projected_carrier e
            (Core.instantiate e.core codomain
               (Core.VRigid (ctx.Context.level, [])))
      | _ -> false)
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
      match Core.force e.Session.core expected with
      | Core.VPi ({ Core.visibility = Core.Explicit; _ }, domain, _) -> (
          match Core.force e.core domain with
          | Core.VDef (id, []) -> Session.builtin e "INTERVAL" = Some id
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
        ({ form = Parse.Raw_app _; _ } as body) )
    when (match Core.force e.core expected with
         | Core.VPi ({ Core.visibility = Core.Explicit; _ }, domain, _) -> (
             match Core.force e.core domain with
             | Core.VFlex _ -> true
             | _ -> false)
         | _ -> false)
         && uses_numeral e body ->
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
      match Core.force e.core expected with
      | Core.VPi
          ( { Core.visibility = Core.Explicit; _ },
            domain,
            { Core.body = Core.Sort _; _ } ) -> (
          match Core.force e.core domain with
          | Core.VFlex _ -> (
              let spelling = Session.text e head.first in
              Context.lookup ctx spelling < 0
              && (not (String.equal spelling (Session.text e name)))
              &&
              match Session.find_entity e head with
              | Some (Session.Global { id; _ }) ->
                  Session.builtin e "PATHP" = Some id
              | _ -> false)
          | Core.VDef (id, [])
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
