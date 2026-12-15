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

(* The template belongs to a checked telescope. Limit substitution to a
   small expression whose free variables all have entries. In particular
   do not copy a metaprogram or an unresolved signature into the client. *)
let carrier_template e arity body =
  let rec count depth left = function
    | _ when left <= 0 -> 0
    | Core.Var i when i >= 0 && i < depth -> left - 1
    | Core.Def _ -> left - 1
    | Core.Meta i when Option.is_some e.Session.core.metas.(i).Core.solution ->
        left - 1
    | Core.App (f, x) -> count depth (count depth (left - 1) f) x
    | Core.Lam
        ( {
            Core.tactic = None;
            Core.transport_levels = Core.Unknown_levels | Core.Closed_levels _;
            _;
          },
          b ) ->
        count (depth + 1) (left - 1) b
    | Core.Lam
        ( {
            Core.tactic = None;
            Core.transport_levels = Core.Open_levels (d, c);
            _;
          },
          b ) ->
        let left = count depth (left - 1) d in
        let left = count depth left c in
        count (depth + 1) left b
    | Core.Sort (Core.Universe l) -> count depth (left - 1) l
    | _ -> 0
  in
  match body with
  | Core.App (Core.App (Core.App (Core.App (Core.Def eq, _), _), _), _) ->
      Session.builtin e "EQUIV" = Some eq && count arity 129 body > 0
  | _ -> false

(* Two visible operands after any leading ordinary hidden parameters.
   Start from the actual closure so its syntax and environment agree. *)
let equivalence_result e type_ =
  let rec result arity count (binder : Core.binder) body =
    if
      arity > 16 || binder.Core.irrelevant || binder.erased
      || binder.tactic <> None
    then false
    else
      match (binder.visibility, count, body) with
      | Core.Explicit, 1, body -> carrier_template e arity body
      | Core.Explicit, 0, Core.Pi (b, _, body) -> result (arity + 1) 1 b body
      | Core.Implicit, 0, Core.Pi (b, _, body) -> result (arity + 1) 0 b body
      | _ -> false
  in
  match type_ with
  | Core.VPi (b, _, { Core.env = []; Core.body }) -> result 1 0 b body
  | _ -> false

(* The closure of a local function type can come from a shorter
   telescope. Reuse a slot only if it is still the very same rigid
   variable. Refined, let-bound and inaccessible variables need the
   ordinary check. *)
let rigid_substitution core ctx env =
  (* The captured slots of an unrefined telescope are in descending level
     order. Traverse all three context lists in lockstep, skipping newer
     binders once. A reordered environment takes the ordinary path. *)
  let rec collect level values binders bound acc = function
    | [] -> Some (List.rev acc)
    | { Core.operand_raw = Core.VRigid (slot, []) } :: rest as pending
      when slot >= 0 && slot <= level -> (
        match (values, binders, bound) with
        | _ :: vs, _ :: bs, _ :: flags when slot < level ->
            collect (level - 1) vs bs flags acc pending
        | ( { Core.operand_raw = Core.VRigid (i, []) } :: vs,
            (binder : Core.binder) :: bs,
            true :: flags )
          when i = slot && not (binder.Core.irrelevant || binder.erased) ->
            collect (level - 1) vs bs flags
              (Core.var (ctx.Context.level - 1 - slot) :: acc)
              rest
        | _ -> None)
    | _ -> None
  in
  collect (ctx.level - 1)
    (Core.observed_fields core ctx.env)
    ctx.binders ctx.bound []
    (Core.observed_fields core env)

(* Read the domains before substituting the next checked parameter. *)
let parameter_domains e family arguments =
  let rec collect ty acc = function
    | [] -> Some (List.rev acc)
    | (syntax, value) :: rest -> (
        match Core.force e.Session.core ty with
        | Core.VPi
            ({ Core.irrelevant = false; Core.erased = false; _ }, known, next)
          ->
            collect
              (Core.instantiate e.core next value)
              ((syntax, value, known) :: acc)
              rest
        | _ -> None)
  in
  collect (Core.global e.core family).Core.type_value [] arguments

let rec apply_parameters e ctx term ty = function
  | [] -> Some (term, ty)
  | (syntax, value, known) :: rest -> (
      match Core.force e.Session.core ty with
      | Core.VPi
          ( {
              Core.visibility = Core.Implicit;
              Core.irrelevant = false;
              Core.erased = false;
              Core.tactic = None;
              _;
            },
            wanted,
            next )
        when Core.convertible e.core ctx.Context.level known wanted ->
          apply_parameters e ctx
            (Core.App (term, syntax))
            (Core.instantiate e.core next value)
            rest
      | _ -> None)

let ordinary_hidden (b : Core.binder) =
  b.Core.visibility = Core.Implicit
  && (not (b.irrelevant || b.erased))
  && b.tactic = None

let ordinary_visible (b : Core.binder) =
  b.Core.visibility = Core.Explicit
  && (not (b.irrelevant || b.erased))
  && b.tactic = None

(* Sections can abstract the two carriers in level, type, level, type
   order. Test the equivalence domain with four fresh variables. *)
let inverse_section e ctx ty =
  match ty with
  | Core.VPi
      ( f,
        _,
        {
          Core.env = [];
          Core.body =
            Core.Pi
              ( a,
                Core.Sort (Core.Universe (Core.Var 0)),
                Core.Pi
                  ( g,
                    _,
                    Core.Pi
                      ( b,
                        Core.Sort (Core.Universe (Core.Var 0)),
                        Core.Pi (w, _, Core.Pi (y, Core.Var 1, Core.Var 4)) ) )
              );
        } )
    when ordinary_hidden f && ordinary_hidden a && ordinary_hidden g
         && ordinary_hidden b && ordinary_visible w && ordinary_visible y -> (
      match Session.builtin e "EQUIV" with
      | None -> false
      | Some eq ->
          let v i = Core.VRigid (ctx.Context.level + i, []) in
          let rec open_at t i =
            match Core.force e.Session.core t with
            | Core.VPi (_, domain, next) ->
                if i = 4 then
                  let expected =
                    Core.eval e.core
                      [
                        { Core.operand_raw = v 3 };
                        { Core.operand_raw = v 2 };
                        { Core.operand_raw = v 1 };
                        { Core.operand_raw = v 0 };
                      ]
                      (Core.App
                         ( Core.App
                             ( Core.App
                                 (Core.App (Core.Def eq, Core.Var 3), Core.Var 1),
                               Core.Var 2 ),
                           Core.Var 0 ))
                  in
                  Core.convertible e.core (ctx.level + 4) domain expected
                else open_at (Core.instantiate e.core next (v i)) (i + 1)
            | _ -> false
          in
          open_at ty 0)
  | _ -> false

let supply_carriers e ctx term type_ raw env eq inverse params =
  let known p =
    ( Quotation.substitute ~lambda_annotations:true e.Session.core raw p,
      Core.eval e.core env p )
  in
  match parameter_domains e eq (List.map known params) with
  | Some [ l; r; a; b ] ->
      apply_parameters e ctx term type_
        (if inverse then [ l; a; r; b ] else [ l; r; a; b ])
  | _ -> None

(* A composition of R x y and R y z returning R x z, with zero or
   more leading parameters for each object. *)
let composition_signature relation width type_ =
  let count = 3 * (width + 1) in
  let edge n i j t =
    let rec take k t =
      if k < 0 then match t with Core.Def h -> h = relation | _ -> false
      else
        match t with
        | Core.App (fn, Core.Var index) ->
            let pos =
              if k = (2 * width) + 1 then count - 3 + j
              else if k = 2 * width then count - 3 + i
              else if k >= width then ((j - 1) * width) + k
              else (i * width) + k
            in
            index = n - 1 - pos && take (k - 1) fn
        | _ -> false
    in
    take ((2 * width) + 1) t
  in
  let rec check n = function
    | Core.Pi (binder, _, body) when n < count && ordinary_hidden binder ->
        check (n + 1) body
    | Core.Pi (p, left, Core.Pi (q, right, result))
      when n = count && ordinary_visible p && ordinary_visible q ->
        edge count 0 1 left
        && edge (count + 1) 1 2 right
        && edge (count + 2) 0 2 result
    | _ -> false
  in
  check 0 type_

(* The outer proof already gives R x z. Keep the checked argument syntax
   before evaluation unfolds R into a dependent pair. *)
let endpoints e = function
  | Core.App
      ( Core.App
          ( Core.App (Core.App (Core.Def f, _), _),
            (Core.App (Core.App (_, _), _) as a) ),
        _ )
    when Session.builtin e "EQUIVFUN" = Some f -> (
      match Core.spine_view [] a with
      | ( Core.Def relation,
          (([ _; _ ] | [ _; _; _; _ ] | [ _; _; _; _; _; _ ]) as args) ) ->
          Some (relation, (List.length args - 2) / 2, args)
      | _ -> None)
  | _ -> None

(* Reuse the first object's level syntax only when the actual levels
   of the middle object agree. Compare under a fresh pair component so
   that no projected variable can escape. *)
let same_middle_levels e ctx env prefix levels =
  let rec check prefix = function
    | [] -> true
    | (_, level, Core.VDef (id, [])) :: rest when id = Core.level_type -> (
        match prefix with
        | Core.App (fn, argument) ->
            let actual =
              Core.eval e.Session.core
                ({ Core.operand_raw = Core.VRigid (ctx.Context.level, []) }
                :: env)
                argument
            in
            Core.convertible e.core (ctx.level + 1) actual level
            && check fn rest
        | _ -> false)
    | _ -> false
  in
  check prefix (List.rev levels)

let apply_objects e ctx term type_ relation width args (middle, env, prefix) =
  let params = List.map (fun t -> (t, Session.eval e ctx t)) args in
  match parameter_domains e relation params with
  | None -> None
  | Some ps -> (
      let left = Context.take width ps in
      let right = Context.take width (Context.drop width ps) in
      match Context.drop (width * 2) ps with
      | [ x; z ] when same_middle_levels e ctx env prefix left ->
          apply_parameters e ctx term type_
            (left @ left @ right @ [ x; middle; z ])
      | _ -> None)

(* The second projection has declared type R (f y) x. Require the
   very same checked x in the captured slot. The pair binder itself
   cannot witness x. Do not invert a reduced application of R. *)
let proof_middle e relation width ty ((_, value, _) as middle) =
  let rec prefix n = function
    | Core.Def id -> n = 0 && id = relation
    | Core.App (fn, _) when n > 0 -> prefix (n - 1) fn
    | _ -> false
  in
  match Core.observed e.Session.core (Core.force e.Session.core ty) with
  | Core.VDef
      ( sigma,
        Core.EApp
          {
            Core.operand_raw =
              Core.VLam
                ( _,
                  {
                    Core.body = Core.App (Core.App (rel, _), Core.Var i);
                    Core.env;
                  } );
          }
        :: _ )
    when Session.builtin e "SIGMA" = Some sigma
         && i > 0 && i <= 32
         && prefix (2 * width) rel -> (
      match List.nth_opt env (i - 1) with
      | Some x when Core.force_operand e.Session.core x == value ->
          Some (middle, env, rel)
      | _ -> None)
  | _ -> None

let explicit_operand a =
  a.Operators.arg_visibility = Core.Explicit
  && a.arg_name = None && a.arg_checker = None && a.arg_binders = []

(* Only direct references to a closed signature. Leave notation,
   aliases, macros and local shadowing to ordinary elaboration. *)
let global_application_tree e ctx (tree : Parse.expr Mixfix.tree) =
  match tree with
  | Mixfix.Apply
      ( Mixfix.Leaf ({ form = Parse.Ident; first; last } as atom),
        (([ _; _ ] | [ _; _; _ ]) as args) )
    when first = last
         && Context.lookup ctx (Session.text e first) < 0
         && Option.is_none (Heads.macro_entity e ctx atom) -> (
      match Session.find_entity e atom with
      | Some (Session.Global { id; prefix = 0; _ }) ->
          let args = List.map (Operators.argument_of e) args in
          if List.for_all explicit_operand args then Some (atom, id, args)
          else None
      | _ -> None)
  | _ -> None

let global_application e ctx expr =
  global_application_tree e ctx (Operators.tree_of e ctx expr)

(* A parenthesized partial map can need its last argument to infer
   the two function domains. Only regroup a closed prefix application
   whose source and target use the same binary datatype. *)
let binary_map e data id =
  let rec head = function
    | Core.App (fn, _) ->
        Core.tick e.Session.core;
        head fn
    | Core.Def owner -> owner = data
    | _ -> false
  in
  let rec signature = function
    | Core.Pi ({ visibility = Core.Implicit; _ }, _, body) ->
        Core.tick e.core;
        signature body
    | Core.Pi
        ( { visibility = Core.Explicit; _ },
          Core.Pi _,
          Core.Pi
            ( { visibility = Core.Explicit; _ },
              Core.Pi _,
              Core.Pi
                ( { visibility = Core.Explicit; _ },
                  Core.App (Core.App (input, _), _),
                  Core.App (Core.App (output, _), _) ) ) ) ->
        head input && head output
    | _ -> false
  in
  signature (Core.global e.core id).Core.type_

(* A parenthesized map needs its source argument and an overloaded
   path constructor needs the expected datatype. Keep a resolved
   prefix together with its last argument, preserving each operand. *)
let grouped_application e ctx (tree : Parse.expr Mixfix.tree) expected =
  let rec constructor (expr : Parse.expr) =
    match expr.form with
    | Parse.Paren inner ->
        Core.tick e.Session.core;
        constructor inner
    | Parse.Raw_app (({ form = Parse.Ident; first; last } as head) :: _)
      when first = last && Context.lookup ctx (Session.text e first) < 0 -> (
        match Session.find_entity e head with
        | Some (Session.Constructors (_ :: _ :: _)) -> (
            match Operators.tree_of e ctx expr with
            | Mixfix.Apply (Mixfix.Leaf atom, _) as prefix when atom == head ->
                Some prefix
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  match (tree, expected) with
  | ( Mixfix.Apply
        ( Mixfix.Leaf { Parse.form = Parse.Paren inner; _ },
          ([ Mixfix.Leaf { form = (Parse.Ident | Parse.Paren _) as arg; _ } ] as
           args) ),
      Core.VDef (data, _) )
    when Option.is_some (Session.datatype_of e data) -> (
      let fallback () =
        if Options.cubical e.options = `None then tree
        else
          match constructor inner with
          | Some head -> Mixfix.Apply (head, args)
          | None -> tree
      in
      match (inner.form, arg) with
      | Parse.Raw_app [ _; _; _ ], Parse.Paren _ -> (
          let prefix = Operators.tree_of e ctx inner in
          match global_application_tree e ctx prefix with
          | Some (_, id, [ _; _ ]) when binary_map e data id ->
              Mixfix.Apply (prefix, args)
          | _ -> fallback ())
      | _ -> fallback ())
  | _ -> tree

(* An instance may compute the very first binder of a lambda. Inside
   another lambda its search can wait for the outer domain to settle,
   since that domain might expose instance fields. Keep the goal live
   until checking the enclosing result has constrained those fields. *)
let waits_for_instance e expected =
  e.Session.instance_obligations <> []
  &&
  match Core.force e.core expected with
  | Core.VBlocked (_, _, blocker) when blocker >= 0 ->
      Instances.try_blocker e blocker = `Waiting
  | _ -> false

(* A pending instance can compute a projection under a sum, as
   in [Choice (n ≡ zero) (n ≡ index i)]. Wait only on a projected
   instance or a computation blocked by it. A rigid application
   mentioning the instance is still rigid. *)
let waits_for_projected_index e spine =
  let projected operand =
    match Core.force e.Session.core (Core.force_operand e.core operand) with
    | Core.VFlex (meta, Core.EProj _ :: _)
    | Core.VBlocked (_, Core.EProj _ :: _, meta)
      when meta >= 0 ->
        List.exists
          (fun goal ->
            Core.tick e.core;
            Metas.instance_meta goal = meta)
          e.instance_obligations
    | _ -> false
  in
  let equality = function
    | Core.EApp operand -> (
        Core.tick e.core;
        match Core.force e.core (Core.force_operand e.core operand) with
        | Core.VDef (id, Core.EApp right :: Core.EApp left :: _)
          when Session.builtin e "EQUALITY" = Some id ->
            projected left || projected right
        | _ -> false)
    | _ -> false
  in
  List.exists equality spine

(* A view of the UI library that may wait or fail, where one that does
   neither is expected, needs a boundary. The type error says which. *)
let html_hint (diagnostic : Session.diagnostic) =
  let message = diagnostic.message in
  let mentions word =
    let size = String.length word in
    let rec from index =
      index + size <= String.length message
      && (String.sub message index size = word || from (index + 1))
    in
    from 0
  in
  (* An error row prints as [faults r n c]; [never] is the row of no error. *)
  let fails =
    (mentions "mayFail" && mentions "never")
    || mentions "(faults false false false)"
       && (mentions "(faults true"
          || mentions "(faults false true"
          || mentions "(faults false false true")
  in
  let hint =
    if not (mentions "!=<") then None
    else if mentions "mayWait" && mentions "ready" then
      Some
        "This expression depends on an asynchronous signal. Consider wrapping \
         it in <Suspense>."
    else if fails then
      Some "This expression may fail. Consider wrapping it in <ErrorBoundary>."
    else None
  in
  match hint with
  | Some hint when not (mentions hint) ->
      { diagnostic with message = message ^ ". " ^ hint }
  | _ -> diagnostic

let rec check e ctx (expr : Parse.expr) expected =
  Core.tick e.Session.core;
  Core.set_origin e.core expr.first;
  match expr.form with
  | Parse.Paren inner -> check e ctx inner expected
  | Parse.Idiom alternatives ->
      check_tree e ctx (Operators.idiom e ctx expr alternatives) expected
  | Parse.Html root -> (
      try check_tree e ctx (Operators.html e ctx expr root) expected
      with Session.Error diagnostic ->
        raise (Session.Error (html_hint diagnostic)))
  | Parse.Do (statements, result) ->
      let statements = do_statements e ctx expr statements result in
      check_do e ctx expr statements result expected
  | Parse.Do_continuation (statements, result) ->
      check_do e ctx expr statements result expected
  | Parse.Lambda _
    when Options.cubical e.options <> `None
         &&
         match Core.force e.core expected with
         | Core.VFlex _ -> true
         | _ -> waits_for_lambda_domain e ctx expr expected ->
      (* A later operand can determine whether the binder belongs to
         a path or an ordinary function. *)
      postpone_lambda e ctx expr expected
  | Parse.Lambda
      ({ pattern = Some _; visibility = Explicit; type_ = None; _ } :: _, _)
    when e.defer_local_types && e.compile_time > 0
         && Options.cubical e.options <> `None
         && waits_for_telescope e ctx expected ->
      (* An erased local operand can be quoted by a declaration whose
         signature is determined by its use. Splitting on a pair too
         early can tie the result family to the input projections. *)
      postpone_lambda e ctx expr expected
  | Parse.Lambda _ when waits_for_instance e expected ->
      postpone_lambda e ctx expr expected
  | Parse.Lambda (bindings, body) ->
      check_lambda e ctx expr.first
        (Operators.lambda_names e bindings)
        body expected
  | Parse.Ext_lambda (Some _, _) when e.compile_time = 0 ->
      Session.fail e expr.first
        "[LambdaIsErased] Erased pattern-matching lambdas may only be used in \
         erased contexts"
  | Parse.Ext_lambda (_, clauses) when List.for_all face_clause clauses ->
      check_system e ctx expr.first clauses expected
  | Parse.Ext_lambda (_, clauses) when leading_variable e clauses <> None -> (
      match Core.force e.core expected with
      | Core.VFlex _ -> postpone_lambda e ctx expr expected
      | _ -> check_variable_then_system e ctx expr clauses expected)
  | Parse.Ext_lambda (_, clauses) when waits_for_domain e ctx clauses expected
    ->
      postpone_lambda e ctx expr expected
  | Parse.Absurd_lambda visibility
    when waits_for_empty_domain e ctx
           (Operators.visibility_of visibility)
           expected ->
      postpone_lambda e ctx expr expected
  | Parse.Absurd_lambda _ | Parse.Ext_lambda _ ->
      (* Compile written hidden patterns before inserting any omitted ones. *)
      e.hooks.extended_lambda e ctx expr expected
  | Parse.Question -> (
      (* A goal is never success by itself. A solver may propose a term; it
         is accepted only after the kernel checker confirms its type. *)
      match e.hooks.solve with
      | None -> Session.fail e expr.first "unsolved goal"
      | Some solve -> (
          match
            solve
              {
                Session.goal_core = e.core;
                Session.goal_ctx = ctx;
                Session.goal_type = expected;
              }
              expr
          with
          | Some term when Kernel.verify e ctx term expected -> term
          | _ -> Session.fail e expr.first "unsolved goal"))
  | Parse.Let (declarations, body) -> (
      match Core.force e.core expected with
      | Core.VPi (binder, domain, closure)
        when binder.Core.visibility <> Core.Explicit
             && List.exists
                  (fun (d : Parse.declaration) ->
                    Core.tick e.core;
                    match d.decl with
                    | Clause { lhs = { form = Record_expr _; _ }; _ } -> true
                    | _ -> false)
                  declarations ->
          (* The record may itself be an implicit function. Its inserted
             argument must see the same hidden binder as the projected
             field's use. Introduce it before checking the binding. *)
          let inner = Session.bind e ctx "" binder domain in
          Core.Lam
            ( binder,
              check e inner expr
                (Core.instantiate e.core closure
                   (Core.VRigid (ctx.Context.level, []))) )
      | _ ->
          fst
            (e.hooks.local_block_term e ctx declarations (fun ctx ->
                 (check e ctx body expected, expected))))
  | Parse.Generated key -> generated e key ctx expected
  | Parse.Underscore when e.erasing <> 0 ->
      (* Keep the whole evidence goal visible to conversion. An inserted
         hidden lambda would conceal its metavariable under the erased head. *)
      let meta = Core.meta_count e.core in
      let term = Metas.typed_meta e ctx expr.first expected in
      Core.mark_irrelevant_goal e.core meta;
      term
  | _ -> (
      match Core.force e.core expected with
      | Core.VPi (binder, domain, closure)
        when binder.Core.visibility <> Core.Explicit ->
          let inner = Session.bind e ctx "" binder domain in
          Core.Lam
            ( binder,
              check e inner expr
                (Core.instantiate e.core closure (Core.VRigid (ctx.level, [])))
            )
      | reduced -> (
          match expr.form with
          | Parse.Underscore -> Metas.typed_meta e ctx expr.first reduced
          | Parse.Record_expr fields ->
              record_expression e ctx expr fields [] reduced
          | Parse.Record_from_modules (fields, modules) ->
              record_expression e ctx expr fields modules reduced
          | Parse.Record_update (original, fields) ->
              check_record_update e ctx expr original fields reduced
          | Parse.Ident | Parse.Raw_app _ ->
              check_tree e ctx
                (Operators.tree_of e ctx expr)
                (Heads.comparison_family e expected reduced)
          | _ ->
              let term, inferred = infer e ctx expr in
              Heads.check_implicit e ctx expr.first term inferred reduced))

(* Agda's [TacticAttributeNotAllowed]: only a function type's binders take
   a tactic. One on an explicit or instance binder is ignored first. *)
and refuse_tactic e visibility tactic =
  match Metas.hidden_tactic e visibility tactic with
  | None -> ()
  | Some (tactic : Parse.expr) ->
      Session.fail e tactic.first "The @tactic attribute is not allowed here"

and check_lambda ?continuation ?(shared = None) e ctx token names body expected
    =
  match names with
  | [] -> (
      match continuation with
      | None -> check e ctx body expected
      | Some rest -> rest ctx expected)
  | (name, spelling, visibility, annotation, irrelevant, erased, pattern, tactic)
    :: rest -> (
      refuse_tactic e visibility tactic;
      (* [λ {A = X} → …] binds the hidden argument named [A]. *)
      let argument, pattern =
        match pattern with
        | Some { Parse.form = Parse.Named (argument, _); _ } ->
            (Some (Session.text e argument), None)
        | _ -> (None, pattern)
      in
      let matches (binder : Core.binder) =
        binder.Core.visibility = visibility
        &&
        match argument with
        | None -> true
        | Some argument -> String.equal binder.name argument
      in
      match Core.force e.Session.core expected with
      | Core.VPi (binder, domain, closure) ->
          if matches binder && erased && not binder.Core.erased then
            Session.unsupported e name
              "an erased lambda binder for an argument that is not erased"
          else if matches binder then (
            let shared =
              match annotation with
              | None -> None
              | Some annotation ->
                  let written =
                    match shared with
                    | Some (previous, written) when previous == annotation ->
                        written
                    | _ -> annotation_type e ctx annotation
                  in
                  Session.unify e ctx name written domain;
                  share_annotation annotation written rest
            in
            Sizes.require_inhabited_domain e ctx token domain;
            let inner =
              Session.bind e ctx
                (if spelling = "_" then "" else spelling)
                { binder with Core.name = spelling }
                domain
            in
            let expected =
              Core.instantiate e.core closure
                (Core.VRigid (ctx.Context.level, []))
            in
            let term =
              match pattern with
              | None ->
                  check_lambda_tail ?continuation ~shared e inner token rest
                    body expected
              | Some pattern ->
                  if irrelevant || binder.irrelevant then
                    Session.unsupported e name
                      "an irrelevant pattern in a lambda binder";
                  Binders.scoped_pattern ~lambda:true e inner pattern domain
                    (fun inner ->
                      check_lambda ?continuation ~shared e inner token rest body
                        expected)
            in
            Core.Lam ({ binder with Core.name = spelling }, term))
          else if binder.visibility <> Core.Explicit then
            let inner = Session.bind e ctx "" binder domain in
            Core.Lam
              ( binder,
                check_lambda ?continuation ~shared e inner token names body
                  (Core.instantiate e.core closure
                     (Core.VRigid (ctx.level, []))) )
          else
            Session.fail e name
              "this binder is hidden but the expected argument is not"
      | Core.VBlocked (_, _, blocker)
        when blocker >= 0 && Instances.resolve_blocker e blocker ->
          check_lambda ?continuation ~shared e ctx token names body expected
      | Core.VFlex _ when Option.is_some argument ->
          Session.fail e name
            "a named lambda binder needs a known function type"
      | Core.VFlex _ as flexible -> (
          match
            Metas.refine_to_function e ctx name
              {
                Core.name = spelling;
                Core.visibility;
                Core.irrelevant = false;
                Core.erased = false;
                Core.tactic = None;
                Core.transport_levels = Core.Unknown_levels;
              }
              flexible
          with
          | Some expected ->
              check_lambda ?continuation ~shared e ctx token names body expected
          | None ->
              Session.fail e name
                ("a lambda cannot have the type " ^ Session.show e ctx flexible)
          )
      | other when Session.path_type e other <> None ->
          let _, family, x, y = Option.get (Session.path_type e other) in
          if annotation <> None then
            Session.fail e name
              ("a lambda with a typed binder is a function, but the expected \
                type is the path type " ^ Session.show e ctx other);
          if
            visibility <> Core.Explicit
            || irrelevant || Option.is_some argument || Option.is_some pattern
          then
            Session.fail e name
              "a path lambda binds one explicit interval variable";
          let binder = { (Core.explicit spelling) with Core.name = spelling } in
          let inner =
            Session.bind e ctx
              (if spelling = "_" then "" else spelling)
              binder
              (Session.interval_type e name)
          in
          let target = Core.apply e.core family (Core.VRigid (ctx.level, [])) in
          let body =
            check_lambda_tail ?continuation ~shared e inner token rest body
              target
          in
          path_boundary e ctx name family body x y;
          Core.Lam (binder, body)
      | other ->
          Session.fail e name
            ("a lambda cannot have the type " ^ Session.show e ctx other))

and check_lambda_tail ?continuation ~shared e inner token rest body target =
  match rest with
  | (name, _, Core.Explicit, None, false, false, None, None) :: more
    when Options.cubical e.Session.options <> `None
         && Option.is_none continuation
         && (match Core.force e.core target with
            | Core.VFlex _ -> true
            | t when more = [] && Option.is_some (Session.path_type e t) -> (
                (* A grouped [λ p i → f (p i)] needs the same check as
                   [λ p → λ i → f (p i)]. Its result is already a path,
                   but a later operand can decide whether [p] is one too. *)
                match body.form with
                | Parse.Raw_app ({ form = Parse.Ident; _ } :: args) ->
                    let pending =
                      pending_interval_argument e inner (Session.text e name)
                    in
                    pending body || List.exists pending args
                | _ -> false)
            | _ -> false)
         && List.for_all
              (fun binder ->
                Core.tick e.core;
                match binder with
                | _, _, Core.Explicit, None, false, false, None, None -> true
                | _ -> false)
              more ->
      (* Check [λ i j k → t] like [λ i → λ j k → t]. A later
         operand may determine the dimension of the entire tail. *)
      let binding : Parse.binding =
        {
          visibility = Explicit;
          names = name :: List.map (fun (n, _, _, _, _, _, _, _) -> n) more;
          type_ = None;
          irrelevant = false;
          erasure = None;
          tactic = None;
          pattern = None;
          local = None;
        }
      in
      let tail : Parse.expr =
        { first = name; last = body.last; form = Lambda ([ binding ], body) }
      in
      postpone_lambda e inner tail target
  | _ -> check_lambda ?continuation ~shared e inner token rest body target

(* A binder's written type is checked in compile-time mode. *)
and annotation_type e ctx annotation =
  Session.erased_position e true (fun () ->
      Session.eval e ctx (fst (check_type e ctx annotation)))

(* A path lambda's body, under its interval variable, must be [x] at [i0]
   and [y] at [i1]. *)
and path_boundary e ctx token family body x y =
  List.iter
    (fun (name, expected) ->
      let endpoint =
        match Session.builtin e name with
        | Some id -> Core.VDef (id, [])
        | None -> Session.fail e token ("a path needs the " ^ name ^ " builtin")
      in
      let actual =
        Core.eval e.Session.core
          ({ Core.operand_raw = endpoint } :: ctx.Context.env)
          body
      in
      Core.set_origin e.core token;
      try Core.equate e.core ctx.level actual expected
      with Core.Mismatch ->
        Session.fail e token
          (Printf.sprintf "%s != %s of type %s"
             (Session.show e ctx actual)
             (Session.show e ctx expected)
             (Session.show e ctx (Core.apply e.core family endpoint))))
    [ ("IZERO", x); ("IONE", y) ]

(* Upstream's [checkPrimTrans]. [primTransp {ℓ} A φ] must be applied at
   least to its line and formula, and the line must be constant where [φ]
   holds: under each assignment of endpoints that makes [φ] [i1], [A] equals
   [λ _ → A i0]. Every application of a Kan operation that the elaborator
   builds from source passes here. *)
and check_kan_application e ctx token term =
  let rec spine term arguments =
    match term with
    | Core.App (fn, argument) -> spine fn (argument :: arguments)
    | head -> (head, arguments)
  in
  match spine term [] with
  | Core.Def id, arguments -> (
      match (Core.global e.Session.core id).Core.definition with
      | Core.Primitive (Core.Kan (Core.Glue equiv_fun, names)) -> (
          match arguments with
          | la :: lt :: type_ :: face :: family :: equiv :: side :: base :: _ ->
              glue_boundary e ctx token names face side base (fun at value ->
                  Core.glue_image e.core equiv_fun (at la) (at lt) (at type_)
                    (at family) (at equiv) value)
          | _ ->
              Session.fail e token
                (Session.text e token ^ " must be fully applied"))
      | Core.Primitive (Core.Kan (Core.Glue_universe transport, names)) -> (
          match arguments with
          | level :: face :: family :: _ :: side :: base :: _ ->
              glue_boundary e ctx token names face side base (fun at value ->
                  Core.transport_back e.core names transport (at level)
                    (at family) value)
          | _ ->
              Session.fail e token
                (Session.text e token ^ " must be fully applied"))
      | Core.Primitive (Core.Kan (Core.Transport, names)) -> (
          match arguments with
          | level :: family :: face :: _ ->
              transport_side_condition e ctx token names level family face
          | _ ->
              Session.fail e token
                (Session.text e token ^ " must be fully applied"))
      | Core.Primitive (Core.Kan (Core.Homogeneous_composition, names)) -> (
          match arguments with
          | _ :: type_ :: face :: sides :: base :: _ ->
              composition_base_condition e ctx token names type_ face sides base
          | _ ->
              Session.fail e token
                (Session.text e token ^ " must be fully applied"))
      | Core.Primitive (Core.Kan (Core.Composition _, names)) -> (
          (* Upstream's [checkPrimComp]: the same condition at [A i0]. *)
          match arguments with
          | _ :: family :: face :: sides :: base :: _ ->
              let type_ =
                Core.App (family, Core.Def names.Core.endpoints.zero)
              in
              composition_base_condition e ctx token names type_ face sides base
          | _ ->
              Session.fail e token
                (Session.text e token ^ " must be fully applied"))
      | _ -> ())
  | _ -> ()

and glue_boundary e ctx token names face side base image =
  List.iter
    (fun restricted ->
      let at term = Core.eval e.Session.core restricted.Context.env term in
      let value = Core.apply e.core (at side) (Core.VDef (Core.erased, [])) in
      let back = image at value in
      let base = at base in
      Core.set_origin e.core token;
      try Core.equate e.core ctx.Context.level base back
      with Core.Mismatch ->
        Session.fail e token
          (Printf.sprintf "%s != %s on the glue face"
             (Session.show e restricted base)
             (Session.show e restricted back)))
    (face_contexts e ctx token names face)

and transport_side_condition e ctx token names level family face =
  let core = e.Session.core in
  List.iter
    (fun restricted ->
      let line = Core.eval core restricted.Context.env family in
      let fresh = Core.VRigid (ctx.Context.level, []) in
      let left = Core.apply core line fresh in
      let right = Core.apply core line (endpoint names false) in
      Core.set_origin core token;
      try Core.equate core (ctx.level + 1) left right
      with Core.Mismatch ->
        let inner =
          Session.bind e restricted "i" (Core.explicit "i")
            (Session.interval_type e token)
        in
        let sort =
          Core.VSort
            (Core.VUniverse
               (Core.apply core (Core.eval core restricted.env level) fresh))
        in
        Session.fail e token
          (Printf.sprintf "%s != %s of type %s"
             (Session.show e inner left)
             (Session.show e inner right)
             (Session.show e inner sort)))
    (face_contexts e ctx token names face)

(* Upstream's [checkPrimHComp]: [u i0] equals [λ _ → a] as a partial element
   of [Partial φ A], that is, wherever [φ] holds. *)
and composition_base_condition e ctx token names type_ face sides base =
  let core = e.Session.core in
  List.iter
    (fun restricted ->
      let at term = Core.eval core restricted.Context.env term in
      let side =
        Core.apply core
          (Core.apply core (at sides) (endpoint names false))
          (Core.VDef (Core.erased, []))
      in
      let base = at base in
      Core.set_origin core token;
      try Core.equate core ctx.Context.level base side
      with Core.Mismatch ->
        Session.fail e token
          (Printf.sprintf "%s != %s of type %s"
             (Session.show e restricted base)
             (Session.show e restricted side)
             (Session.show e restricted (at type_))))
    (face_contexts e ctx token names face)

and endpoint names positive =
  Core.VDef
    ((if positive then names.Core.endpoints.one else names.endpoints.zero), [])

(* A constructor pattern may refine an earlier slot with a term
   containing a later interval coordinate. Refresh from the first
   such definition so dependent sibling fields see the endpoint. *)
and refine_face e (ctx : Session.ctx) slot value =
  let rec earliest lower level = function
    | [] -> lower
    | item :: rest ->
        let item = Core.force_operand e.Session.core item in
        Core.tick e.Session.core;
        let lower =
          match item with
          | Core.VRigid (i, []) when i <> slot -> lower
          | Core.VDef (_, []) | Core.VCon (_, []) | Core.VLit _ -> lower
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
and face_contexts e ctx token names face =
  let core = e.Session.core in
  (* The sides can be a postponed system. Its expected type now fixes
     the leading binder and checking its clauses determines the face. *)
  let formula = Session.eval e ctx face in
  (match Core.force core formula with
  | (Core.VFlex _ | Core.VBlocked _) when e.constructor_obligations <> [] ->
      Metas.settle e;
      ignore (Metas.settle_constructors e)
  | _ -> ());
  let inspect atom =
    match Core.force core atom with
    | Core.VFlex _ | Core.VBlocked _ ->
        Session.unsupported e token
          (Session.text e token ^ ": a formula that waits for a metavariable")
    | atom -> atom
  in
  List.filter_map
    (fun clause -> Core.face_assignment core inspect clause)
    (Core.interval_form core formula)
  |> List.map
       (List.fold_left
          (fun ctx (slot, positive) ->
            refine_face e ctx slot (endpoint names positive))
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

and check_variable_then_system e ctx (expr : Parse.expr) clauses expected =
  let name = Option.get (leading_variable e clauses) in
  match Core.force e.Session.core expected with
  | Core.VPi (binder, domain, closure)
    when binder.Core.visibility = Core.Explicit ->
      let binder = { binder with Core.name } in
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
          (Core.instantiate e.core closure
             (Core.VRigid (ctx.Context.level, [])))
      in
      Core.Lam (binder, body)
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
and check_system e ctx token (clauses : Parse.lam_clause list) expected =
  let core = e.Session.core in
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
    match Core.force core expected with
    | Core.VPi (binder, domain, closure)
      when binder.Core.irrelevant && binder.visibility = Core.Explicit -> (
        match Core.force core domain with
        | Core.VDef (id, [ Core.EApp face ]) when id = is_one ->
            let face = Core.force_operand e.Session.core face in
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
          Session.eval e ctx (check e ctx endpoint (Core.VDef (interval, [])))
        in
        let positive =
          match Core.force core value with
          | Core.VDef (id, []) when id = one -> true
          | Core.VDef (id, []) when id = zero -> false
          | _ ->
              Session.unsupported e endpoint.first
                "a face constraint whose endpoint is not i0 or i1"
        in
        if index < 0 then
          (* Setting a join to zero, for example, fixes both operands.
             A disjunction cannot describe a single clause context. *)
          let term = check e ctx variable (Core.VDef (interval, [])) in
          let face =
            if positive then term
            else Core.App (Core.Def (known "primINeg"), term)
          in
          let refuse () =
            Session.unsupported e variable.first
              "a face constraint that is not a single conjunction of interval \
               variables"
          in
          match Core.interval_form core (Session.eval e ctx face) with
          | [ (_ :: _ as atoms) ] ->
              List.map
                (fun (atom, polarity) ->
                  Core.tick core;
                  match Core.force core atom with
                  | Core.VRigid (slot, [])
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
            match
              Core.force_operand e.Session.core (List.nth ctx.env index)
            with
            | Core.VRigid (level, [])
              when level >= 0 && level < slot
                   && Context.slot_bound ctx level
                   &&
                   match Context.slot_value e.Session.core ctx level with
                   | Core.VRigid (actual, []) -> actual = level
                   | _ -> false ->
                level
            | value -> (
                match Core.force core value with
                | Core.VRigid (level, []) when level = slot -> slot
                | _ ->
                    Session.unsupported e variable.first
                      "a face constraint on a variable that already has a value"
                )
          in
          (match Core.force core (Context.slot_type ctx slot) with
          | Core.VDef (id, []) when id = interval -> ()
          | other ->
              Session.fail e variable.first
                (Printf.sprintf "%s is not of type I, but of type %s"
                   (Session.text e variable.first)
                   (Session.show e ctx other)));
          [ (coordinate, positive) ]
    | _ -> raise (Core.Internal "face constraint")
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
          (Core.VDef ((if positive then one else zero), [])))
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
              raise (Core.Internal "a face clause without a body")
        in
        let inner = restrict literals in
        let proof =
          Core.instantiate core closure (Core.VDef (Core.erased, []))
        in
        let inner =
          Session.bind e inner "" binder (Session.refresh e inner domain)
        in
        let term = check e inner body (Session.refresh e inner proof) in
        (literals, term))
      clauses
  in
  let variable slot = Core.Var (ctx.level - 1 - slot) in
  let operation id left right =
    Core.App (Core.App (Core.Def id, left), right)
  in
  let formula literals =
    match
      List.map
        (fun (slot, positive) ->
          if positive then variable slot
          else Core.App (Core.Def (known "primINeg"), variable slot))
        literals
    with
    | first :: rest -> List.fold_left (operation (known "primIMin")) first rest
    | [] -> raise (Core.Internal "empty face")
  in
  let faces = List.map (fun (literals, _) -> formula literals) checked in
  let join = known "primIMax" in
  let covered =
    match faces with
    | first :: rest -> List.fold_left (operation join) first rest
    | [] -> raise (Core.Internal "empty system")
  in
  (match Core.equate core ctx.level face (Session.eval e ctx covered) with
  | () -> ()
  | exception Core.Mismatch ->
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
                  Core.eval core
                    ({ Core.operand_raw = Core.VDef (Core.erased, []) }
                    :: shared.Context.env)
                    term
                in
                let left = at term and right = at other in
                Core.set_origin core token;
                try Core.equate core ctx.level left right
                with Core.Mismatch -> (
                  let type_ =
                    Session.refresh e shared
                      (Core.instantiate core closure
                         (Core.VDef (Core.erased, [])))
                  in
                  try
                    Core.equate_argument core
                      ~variable_type:(stack_ fun slot ->
                        Context.slot_type shared slot)
                      ctx.level type_ left right
                  with Core.Mismatch ->
                    Session.fail e token
                      (Printf.sprintf "%s != %s of type %s"
                         (Session.show e shared left)
                         (Session.show e shared right)
                         (Session.show e shared type_)))))
          rest;
        agree rest
  in
  agree checked;
  let erased = Core.Def Core.erased in
  (* The kernel rechecks a postponed solution. Keep the result family
     of primPOr available for inferring its type in that check. *)
  let family =
    lazy
      (Core.Lam
         ( binder,
           Core.quote core (ctx.level + 1)
             (Core.instantiate core closure (Core.VRigid (ctx.level, []))) ))
  in
  let rec system = function
    | [ ((_, term), _) ] -> Core.Lam (binder, term)
    | ((_, term), face) :: rest ->
        let others =
          match List.map snd rest with
          | first :: more -> List.fold_left (operation join) first more
          | [] -> raise (Core.Internal "empty system")
        in
        List.fold_left
          (fun fn argument -> Core.App (fn, argument))
          (Core.Def (known "primPOr"))
          [
            erased;
            face;
            others;
            Lazy.force family;
            Core.Lam (binder, term);
            system rest;
          ]
    | [] -> raise (Core.Internal "empty system")
  in
  system (List.combine checked faces)

(* An application one of whose operands is a lambda with clauses. *)
and clause_operand (expr : Parse.expr) =
  let rec clauses (expr : Parse.expr) =
    match expr.form with
    | Parse.Ext_lambda _ | Parse.Absurd_lambda _ -> true
    | Parse.Paren inner -> clauses inner
    | _ -> false
  in
  match expr.form with
  | Parse.Raw_app atoms -> List.exists clauses atoms
  | Parse.Paren inner -> clause_operand inner
  | _ -> false

(* A lambda with clauses cannot match on an argument whose type is still a
   metavariable. Agda postpones it until the type is known; here it waits
   with the ambiguous constructors, and is checked as it stands if nothing
   settles the type. A clause that only binds variables is checked now. *)
and waits_for_telescope ?(record_patterns = false) e ctx expected =
  let rec domain level type_ =
    match Core.force e.Session.core type_ with
    | Core.VFlex _ -> true
    | Core.VPi (binder, domain_type, closure) ->
        if binder.Core.visibility = Core.Explicit then
          (match Core.force e.core domain_type with
          | Core.VFlex _ -> true
          | Core.VDef (data, Core.EApp right :: Core.EApp left :: _)
            when record_patterns && Session.builtin e "EQUALITY" = Some data ->
              (* Matching [refl] in [{n} → ?x ≡ suc n] can depend on a
                 later use of the result. Give the use a chance
                 to determine the endpoint before splitting. *)
              let flexible operand =
                match Core.force e.core (Core.force_operand e.core operand) with
                | Core.VFlex _ -> true
                | _ -> false
              in
              flexible left || flexible right
          | Core.VDef (data, (_ :: _ as spine)) as value when record_patterns
            -> (
              (* A known record head can hide a field whose type is still
                 open. In [(_ , refl)] a later operand can supply the
                 family of the second projection before the nested split. *)
              match Session.datatype_of e data with
              | Some { Core.record = true; Core.defined = true; _ } ->
                  Session.term_has_meta e (Core.quote e.core level value)
              | _ ->
                  e.instance_postponing > 0
                  && e.instance_obligations <> []
                  && waits_for_projected_index e spine)
          | _ -> false)
          ||
          (* The result can depend on what the match learns, so it waits for
             the result as well. *)
          match
            Core.force e.core
              (Core.instantiate e.core closure (Core.VRigid (level, [])))
          with
          | Core.VFlex _ -> true
          | Core.VDef (id, Core.EApp right :: Core.EApp left :: _)
            when record_patterns && Session.builtin e "EQUALITY" = Some id ->
              (* In [(x : I) → f x ≡ ?g x], a later proof can determine
                 [g]. Splitting [x] first replaces the pattern variable
                 with a constructor in the unknown function's spine. *)
              let right = Core.force_operand e.Session.core right in
              let left = Core.force_operand e.Session.core left in
              let pointwise side =
                match Core.observed e.core (Core.force e.core side) with
                | Core.VFlex
                    ( _,
                      Core.EApp { Core.operand_raw = Core.VRigid (slot, []) }
                      :: _ ) ->
                    slot = level
                | _ -> false
              in
              pointwise right || pointwise left
          | _ -> false
        else
          domain (level + 1)
            (Core.instantiate e.core closure (Core.VRigid (level, [])))
    | _ -> false
  in
  domain ctx.Context.level expected

and waits_for_domain e ctx (clauses : Parse.lam_clause list) expected =
  let rec matches (pattern : Parse.expr) =
    match pattern.form with
    | Parse.Underscore | Parse.Braces _ | Parse.Double_braces _ -> false
    | Parse.Paren inner -> matches inner
    | Parse.Ident when pattern.first = pattern.last -> (
        match Session.find_entity e pattern with
        | Some (Session.Constructors _ | Session.Synonym _ | Session.Ambiguous _)
          ->
            true
        | _ -> false)
    | _ -> true
  in
  let rec first_match = function
    | [] -> false
    | Mixfix.Leaf { Parse.form = Braces _ | Double_braces _; _ } :: rest ->
        first_match rest
    | Mixfix.Leaf pattern :: _ -> matches pattern
    | _ :: _ -> true
  in
  (* An accumulator can precede the first split. An absurd pattern can
     follow one, as in [λ where z _ → refl; w ()]. Its index may still
     depend on a later operand. Inspect aligned explicit binders with
     fresh variables, without guessing constructor refinements. *)
  let is_absurd = function
    | Mixfix.Leaf { Parse.form = Parse.Absurd; _ } -> true
    | _ -> false
  in
  let rec later split level type_ = function
    | [] -> false
    | pattern :: rest -> (
        Core.tick e.core;
        match Core.force e.core type_ with
        | Core.VPi ({ visibility = Core.Explicit; _ }, domain, body) -> (
            let next split =
              rest <> []
              && later split (level + 1)
                   (Core.instantiate e.core body (Core.VRigid (level, [])))
                   rest
            in
            match pattern with
            | Mixfix.Leaf { Parse.form = Braces _ | Double_braces _; _ } ->
                false
            | Mixfix.Leaf { form = Absurd; _ } ->
                Session.term_has_meta e (Core.quote e.core level domain)
            | _ when split -> next true
            | Mixfix.Leaf
                ({ Parse.form = Parse.Ident | Parse.Underscore; _ } as atom)
              when not (matches atom) ->
                next false
            | _ ->
                (level > ctx.Context.level
                &&
                match Core.force e.core domain with
                | Core.VFlex _ -> true
                | _ -> false)
                || (List.exists is_absurd rest && next true))
        | _ -> false)
  in
  let clause_matches blocked (clause : Parse.lam_clause) =
    match clause.patterns with
    | [] -> false
    | [ pattern ] -> blocked && matches pattern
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
          let args = Operators.resolve_pattern_arguments e ctx atoms in
          (blocked && first_match args) || later false ctx.level expected args
  in
  (* A written hidden constructor can split before the first visible
     domain. Later operands may determine the hidden carrier. Follow only
     aligned binders and leave implicit insertion to clause checking. *)
  let rec hidden level type_ (patterns : Parse.expr list) =
    match patterns with
    | ({ form = Braces _ | Double_braces _; _ } as atom) :: rest -> (
        Core.tick e.Session.core;
        let visibility, _, inner = Patterns.with_argument atom in
        match Core.force e.core type_ with
        | Core.VFlex _ -> matches inner
        | Core.VPi (binder, domain, body)
          when visibility = binder.Core.visibility ->
            (matches inner
            &&
            match Core.force e.core domain with
            | Core.VFlex _ -> true
            | _ -> false)
            || rest <> []
               && hidden (level + 1)
                    (Core.instantiate e.core body (Core.VRigid (level, [])))
                    rest
        | _ -> false)
    | _ -> false
  in
  List.exists
    (fun (c : Parse.lam_clause) -> hidden ctx.Context.level expected c.patterns)
    clauses
  || List.exists
       (clause_matches
          (waits_for_telescope ~record_patterns:true e ctx expected))
       clauses

and postpone_lambda e ctx (expr : Parse.expr) expected =
  Core.set_origin e.Session.core expr.first;
  let constructor_meta = Core.meta_count e.core in
  let term = Metas.typed_meta e ctx expr.first expected in
  e.constructor_obligations <-
    {
      Session.constructor_ctx = ctx;
      Session.constructor_meta;
      Session.constructor_placeholder = Session.eval e ctx term;
      Session.constructor_type = expected;
      Session.constructor_token = expr.first;
      Session.constructor_candidates = [];
      Session.constructor_operands =
        Session.Postponed_lambda
          {
            lambda = expr;
            lambda_scope = e.scope;
            lambda_fixities = e.fixities;
            lambda_notations = e.field_notations;
            lambda_erasing = e.erasing;
            lambda_compile_time = e.compile_time;
          };
    }
    :: e.constructor_obligations;
  term

(* [A → B] without a name for the argument. [.A → B] is a function whose
   argument is irrelevant, [{A} → B] one whose argument is hidden,
   [{{A}} → B] one whose argument is an instance of
   [A], and [@0 A → B] one whose argument is erased: its domain is checked
   in compile-time mode. *)
and function_binder e depth count binder domain_sort codomain_sort =
  match (domain_sort, codomain_sort) with
  | Core.VUniverse d, Core.VUniverse c
    when Options.cubical e.Session.options <> `None -> (
      match (Core.force e.core d, Core.force e.core c) with
      | Core.VLevel (d, []), Core.VLevel (c, []) ->
          { binder with Core.transport_levels = Core.Closed_levels (d, c) }
      | d, c ->
          (* A nested arrow contributes a join. Its atoms must be available
             outside this Pi. Count the maxima and successors copied into
             each binder, including repeated joins in long arrow chains. *)
          let variable = function
            | Core.VRigid (i, []) -> i >= 0 && i < depth
            (* At the top level a generalized level has no arguments.
               Generalization abstracts the evidence along with the Pi. *)
            | Core.VFlex (id, []) -> (
                match e.generalizing with
                | Some g -> g.Session.outer.level = 0 && id >= g.mark
                | None -> false)
            (* A level inferred from a hidden argument can be waiting
               for its type obligation. Only copy its identity substitution
               on this outer context, never an application to the Pi input. *)
            | Core.VFlex (id, (_ :: _ as spine))
              when depth < e.core.max_depth
                   && (not (Core.meta_frozen e.core id))
                   &&
                   match e.generalizing with
                   | Some g -> id >= g.Session.mark
                   | None -> true ->
                Core.charge e.core depth;
                Core.full_context depth (Core.observed_spine e.core spine)
            | _ -> false
          in
          let available = function
            | Core.VLevel (constant, atoms) ->
                let rec fits remaining = function
                  | [] -> true
                  | (atom, offset) :: rest ->
                      remaining > offset && variable atom
                      &&
                      (Core.charge e.core (offset + 1);
                       fits (remaining - offset - 1) rest)
                in
                constant <= e.core.max_depth
                &&
                (Core.charge e.core constant;
                 fits (e.core.max_depth - constant) atoms)
            | value -> variable value
          in
          if available d && available c then
            (* Pending arrows insert [count] binders before this Pi. *)
            let line = Core.quote e.core (depth + count) in
            {
              binder with
              Core.transport_levels = Core.Open_levels (line d, line c);
            }
          else binder)
  | _ -> binder

(* A nondependent arrow contributes a binder to the resulting Pi, but
   its codomain is checked outside that binder. Shift each component
   of a chain once, after checking it in the source context. *)
and under_arrows e ctx count term =
  if count = 0 || ctx.Context.level = 0 then term
  else
    Quotation.map_variables e.Session.core
      (fun bound index -> Core.var (bound + index + count))
      term

and arrow_type e ctx count (expr : Parse.expr) ~erased (domain : Parse.expr)
    codomain =
  let domain, irrelevant =
    match domain.form with
    | Parse.Dot inner -> (inner, true)
    | _ -> (domain, false)
  in
  let domain, visibility =
    match domain.form with
    | Parse.Double_braces ({ form; _ } as inner)
      when match form with Parse.Named _ -> false | _ -> true ->
        (inner, Core.Instance)
    | Parse.Braces ({ form; _ } as inner)
      when match form with Parse.Named _ -> false | _ -> true ->
        (inner, Core.Implicit)
    | _ -> (domain, Core.Explicit)
  in
  let domain_term, domain_sort =
    Session.erased_position e erased (fun () -> check_type e ctx domain)
  in
  let domain_value = Session.eval e ctx domain_term in
  let irrelevant =
    irrelevant || Session.proposition_domain e ctx domain_sort domain_value
  in
  let binder =
    { (Core.explicit "_") with Core.visibility; Core.irrelevant; Core.erased }
  in
  let codomain_term, codomain_sort = arrow_tail e ctx (count + 1) codomain in
  let binder =
    function_binder e ctx.Context.level count binder domain_sort codomain_sort
  in
  ( Core.Pi (binder, under_arrows e ctx count domain_term, codomain_term),
    Metas.function_sort e ctx expr.first domain_sort codomain_sort )

and check_type e ctx expr = arrow_tail e ctx 0 expr

and arrow_tail e ctx count (expr : Parse.expr) =
  Core.set_origin e.Session.core expr.first;
  match expr.form with
  | Parse.Paren inner -> arrow_tail e ctx count inner
  | Parse.Erased_arrow (_, domain, codomain) ->
      arrow_type e ctx count expr ~erased:true domain codomain
  | Parse.Arrow (domain, codomain) ->
      arrow_type e ctx count expr ~erased:false domain codomain
  | _ when count > 0 ->
      let term, sort = check_type e ctx expr in
      (under_arrows e ctx count term, sort)
  | Parse.Pi (bindings, body) ->
      pi_type e ctx (Operators.lambda_names e bindings) body
  | _ -> (
      (* What is not a function type is a term; the sorts in it are used. *)
      let unused = e.sorts_unused in
      e.sorts_unused <- false;
      let term, type_ =
        if clause_operand expr then
          (* A lambda with clauses needs its whole type, which later
             operands can settle: checking against a type to be found
             lets it wait for them, as inference in order would not. *)
          let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
          let term = check e ctx expr type_ in
          (term, type_)
        else
          let term, type_ = infer e ctx expr in
          Heads.insert_implicit e ctx term type_
      in
      e.sorts_unused <- unused;
      match Core.force e.core type_ with
      | Core.VSort sort -> (term, sort)
      | Core.VFlex _ ->
          let sort = Sizes.open_sort e (Metas.fresh_universe_level e ctx) in
          Session.unify e ctx expr.first type_ (Core.VSort sort);
          (term, sort)
      | other ->
          Session.fail e expr.first (Session.show e ctx other ^ " is not a sort")
      )

(* Agda's check of an instance binder's type ([getOutputTypeName]): under its
   hidden and instance binders it must end in a name or a variable, else
   instance search never uses it. *)
and instance_domain e ctx (annotation : Parse.expr) domain =
  let rec instance_type_warning level type_ =
    match Core.force e.Session.core type_ with
    | Core.VPi
        ({ Core.visibility = Core.Implicit | Core.Instance; _ }, _, closure) ->
        instance_type_warning (level + 1)
          (Core.instantiate e.core closure (Core.VRigid (level, [])))
    | Core.VPi _ -> Some Warnings.InstanceArgWithExplicitArg
    | Core.VSort _ -> Some Warnings.InstanceNoOutputTypeName
    | _ -> None
  in
  match instance_type_warning ctx.Context.level domain with
  | Some Warnings.InstanceArgWithExplicitArg ->
      Session.warn e annotation.first InstanceArgWithExplicitArg
        "Instance arguments with explicit arguments are never considered by \
         instance search, so having this instance argument has no effect."
  | Some warning ->
      Session.warn e annotation.first warning
        "Instance arguments whose type is not {Γ} → C, where C evaluates to a \
         postulated type, a parameter type or the name of a data or record \
         type, are never considered by instance search, so having this \
         instance argument has no effect."
  | None -> ()

and pi_type ?(shared = None) e ctx names body =
  match names with
  | [] -> check_type e ctx body
  | (name, spelling, visibility, annotation, irrelevant, erased, pattern, tactic)
    :: rest ->
      Core.set_origin e.Session.core name;
      (* Agda's [checkTacticAttribute]: a tactic is checked against
         [Term → TC ⊤] before the domain, in the context of the binder. *)
      let tactic =
        Option.map
          (fun (tactic : Parse.expr) ->
            check e ctx tactic
              (Session.eval e ctx (Quotation.tactic_type e tactic.first)))
          (Metas.hidden_tactic e visibility tactic)
      in
      let domain_term, domain_sort, domain, shared =
        (* The domain of an erased argument is checked in compile-time mode. *)
        Session.erased_position e erased @@ fun () ->
        match annotation with
        | Some annotation ->
            let term, sort, domain =
              match shared with
              | Some (previous, (domain, sort)) when previous == annotation ->
                  (Session.quote e ctx domain, sort, domain)
              | _ ->
                  let term, sort = check_type e ctx annotation in
                  (term, sort, Session.eval e ctx term)
            in
            if visibility = Core.Instance then
              instance_domain e ctx annotation domain;
            ( term,
              Some sort,
              domain,
              share_annotation annotation (domain, sort) rest )
        | None when e.core.level_universe || Options.cubical e.options <> `None
          ->
            (* A use of the binder in the codomain can determine its domain
               to be Level or the interval, whose sorts are outside the Set
               hierarchy. *)
            let term = Session.fresh_meta e ctx in
            (term, None, Session.eval e ctx term, None)
        | None ->
            let sort = Sizes.open_sort e (Metas.fresh_universe_level e ctx) in
            let term =
              Metas.typed_meta ~unused_domain_sort:e.sorts_unused e ctx name
                (Core.VSort sort)
            in
            (term, Some sort, Session.eval e ctx term, None)
      in
      let irrelevant =
        irrelevant
        ||
        match domain_sort with
        | Some sort -> Session.proposition_domain e ctx sort domain
        | None -> false
      in
      let label, pattern =
        match pattern with
        | Some { Parse.form = Parse.Named (label, _); _ } ->
            (Session.text e label, None)
        | _ -> (spelling, pattern)
      in
      let binder =
        {
          (Core.explicit label) with
          Core.visibility;
          Core.irrelevant;
          Core.erased;
          Core.tactic;
        }
      in
      Metas.refuse_tactic_binder e name binder;
      let inner =
        Session.bind e ctx
          (if spelling = "_" then "" else spelling)
          binder domain
      in
      let codomain_term, codomain_sort =
        match pattern with
        | None -> pi_type ~shared e inner rest body
        | Some pattern ->
            Binders.scoped_pattern e inner pattern domain (fun inner ->
                pi_type ~shared e inner rest body)
      in
      let domain_sort =
        match domain_sort with
        | Some sort -> sort
        | None -> (
            match
              Option.map (Core.force e.core) (Session.type_of e ctx domain)
            with
            | Some (Core.VSort sort) -> sort
            | _ ->
                Core.set_origin e.core name;
                let sort = Core.VUniverse (Metas.fresh_universe_level e ctx) in
                Metas.expect_meta_type ~binder:true e ctx name domain
                  (Core.VSort sort);
                sort)
      in
      let binder =
        function_binder e ctx.Context.level 0 binder domain_sort codomain_sort
      in
      ( Core.Pi (binder, domain_term, codomain_term),
        Metas.function_sort e ctx name domain_sort codomain_sort )

and infer ?(defer_constructor = false) e ctx (expr : Parse.expr) =
  Core.tick e.Session.core;
  Core.set_origin e.core expr.first;
  match expr.form with
  | Parse.Paren inner -> infer ~defer_constructor e ctx inner
  | Parse.Idiom alternatives ->
      infer_tree e ctx (Operators.idiom e ctx expr alternatives)
  | Parse.Html root -> infer_tree e ctx (Operators.html e ctx expr root)
  | Parse.Do (statements, result) ->
      let statements = do_statements e ctx expr statements result in
      infer_do e ctx expr statements result
  | Parse.Do_continuation (statements, result) ->
      infer_do e ctx expr statements result
  | Parse.Ident | Parse.Raw_app _ ->
      infer_tree ~defer_constructor e ctx (Operators.tree_of e ctx expr)
  | Parse.Literal -> (
      let kind = Lex.kind e.tokens expr.first in
      match kind with
      | Lex.Decimal | Lex.Natural | Lex.Negative -> (
          match Session.builtin e "NATURAL" with
          | Some nat ->
              Session.note_literal e ~first:expr.first ~last:expr.first
                "NATURAL" nat;
              let magnitude = Operators.nat_literal e expr.first in
              let negative =
                kind = Lex.Negative && not (Core.natural_zero magnitude)
              in
              let converter =
                if negative then Interface.From_neg else Interface.From_nat
              in
              literal_application e ctx expr converter (Core.Lit magnitude)
                (Core.VDef (nat, []))
          | None ->
              Session.fail e expr.first
                "natural literals need the NATURAL builtin (Agda.Builtin.Nat)")
      | Lex.String | Lex.Character | Lex.Markup_text -> (
          match Lex.literal e.tokens expr.first with
          | Error message -> Session.fail e expr.first message
          | Ok decoded -> (
              let name, term =
                match decoded with
                | Lex.Text bytes -> ("STRING", Core.text bytes)
                | Lex.Scalar scalar ->
                    if scalar >= 0xd800 && scalar <= 0xdfff then
                      Session.fail e expr.first
                        "a character literal cannot be a surrogate";
                    ("CHAR", Core.Character scalar)
              in
              match Session.builtin e name with
              | Some id ->
                  Session.note_literal e ~first:expr.first ~last:expr.first name
                    id;
                  if name = "STRING" then
                    literal_application e ctx expr Interface.From_string
                      (Core.Lit term)
                      (Core.VDef (id, []))
                  else (Core.Lit term, Core.VDef (id, []))
              | None ->
                  Session.fail e expr.first
                    ("this literal needs the " ^ name ^ " builtin")))
      | _ -> raise (Core.Internal "literal token"))
  | Parse.Pi _ | Parse.Arrow _ ->
      let term, sort = check_type e ctx expr in
      (term, Core.VSort sort)
  | Parse.Erased_arrow _ ->
      let term, sort = check_type e ctx expr in
      (term, Core.VSort sort)
  | Parse.Underscore ->
      (* The type of an underscore is unknown too, but the two stay linked:
         the type of its solution determines it. *)
      let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
      (Metas.typed_meta e ctx expr.first type_, type_)
  | Parse.Lambda (bindings, body) ->
      infer_lambda e ctx expr.first (Operators.lambda_names e bindings) body
  | Parse.Let (declarations, body) ->
      e.hooks.local_block_term e ctx declarations (fun ctx -> infer e ctx body)
  | Parse.Question -> Session.fail e expr.first "unsolved goal"
  | Parse.Absurd_lambda _ ->
      Session.fail e expr.first
        "a pattern-matching lambda needs an expected type"
  | Parse.Ext_lambda _ ->
      (* As Agda's [inferExpr], a lambda with clauses is checked against a
         new type metavariable. It waits until a use fixes that type. *)
      let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
      (check e ctx expr type_, type_)
  | Parse.Record_expr fields -> infer_record_expression e ctx expr fields []
  | Parse.Record_from_modules (fields, modules) ->
      infer_record_expression e ctx expr fields modules
  | Parse.Record_update (original, fields) ->
      infer_record_update e ctx expr original fields
  | Parse.Braces _ | Parse.Double_braces _ | Parse.Named _ ->
      Session.fail e expr.first "a hidden argument is not expected here"
  | Parse.Dot _ | Parse.As _ | Parse.Absurd | Parse.Ellipsis ->
      Session.fail e expr.first "this pattern syntax is not an expression"
  | Parse.Equal _ -> Session.unsupported e expr.first "cubical face constraints"
  | Parse.Quote -> Session.unsupported e expr.first "reflection"
  | Parse.Float -> (
      match Session.builtin e "FLOAT" with
      | None ->
          Session.fail e expr.first
            "a floating-point literal needs the FLOAT builtin"
      | Some id -> (
          Session.note_literal e ~first:expr.first ~last:expr.last "FLOAT" id;
          let first = Lex.token e.tokens expr.first
          and last = Lex.token e.tokens expr.last in
          let length = last.#start + last.#length - first.#start in
          if length > 4096 then raise (Core.Resource_exhausted Core.Literal);
          Core.charge e.core length;
          let spelling = Parse.name_text e.tokens expr in
          match float_of_string_opt spelling with
          | Some value -> (Core.Lit (Core.Float value), Core.VDef (id, []))
          | None -> Session.fail e expr.first "invalid floating-point literal"))
  | Parse.Generated key ->
      let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
      (generated e key ctx type_, type_)

and literal_application e ctx (expr : Parse.expr) converter raw type_ =
  let id = Session.literal_converter e converter in
  if id >= 0 then
    let head, converter_type = Heads.global_reference e ctx id 0 in
    let tree = Mixfix.Leaf expr in
    let argument =
      {
        (Operators.argument_of e tree) with
        Operators.arg_checker =
          Some
            (fun ctx expected ->
              Session.unify e ctx expr.first type_ expected;
              raw);
      }
    in
    apply_arguments e ctx expr.first head converter_type [ argument ]
  else if converter = Interface.From_neg then
    Session.fail e expr.first "negative literals need the FROMNEG builtin"
  else (raw, type_)

and infer_do e ctx (origin : Parse.expr) statements result =
  match (statements, result) with
  | [], Parse.Do_result value -> infer e ctx value
  | Parse.Do_let (_, declarations) :: rest, _ ->
      e.Session.hooks.local_block_term e ctx declarations (fun ctx ->
          infer_do e ctx origin rest result)
  | _ -> (
      match do_step e ctx origin statements result with
      | Heads.Head_term (term, type_), arguments ->
          apply_arguments e ctx origin.first term type_ arguments
      | head, arguments ->
          (* A constructor bind takes its type from the expected one. *)
          let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
          let term = do_constructor e ctx origin head arguments type_ in
          (term, type_))

and check_do e ctx (origin : Parse.expr) statements result expected =
  match (statements, result) with
  | [], Parse.Do_result value -> check e ctx value expected
  | Parse.Do_let (_, declarations) :: rest, _ ->
      fst
        (e.Session.hooks.local_block_term e ctx declarations (fun ctx ->
             (check_do e ctx origin rest result expected, expected)))
  | _ -> (
      Core.tick e.core;
      Core.set_origin e.core origin.first;
      match Core.force e.core expected with
      | Core.VPi (binder, domain, closure)
        when binder.Core.visibility <> Core.Explicit ->
          let inner = Session.bind e ctx "" binder domain in
          Core.Lam
            ( binder,
              check_do e inner origin statements result
                (Core.instantiate e.core closure
                   (Core.VRigid (ctx.Context.level, []))) )
      | expected -> (
          match do_step e ctx origin statements result with
          | Heads.Head_term (term, type_), arguments ->
              Heads.check_application ~check:check_argument
                ~apply:apply_arguments e ctx origin.first term type_ arguments
                expected
          | head, arguments ->
              do_constructor e ctx origin head arguments expected))

(* As Agda, [_>>=_] and [_>>_] in a do block can be constructors. *)
and do_constructor e ctx (origin : Parse.expr) head arguments expected =
  match head with
  | Heads.Head_constructors (ids, reference) ->
      Heads.check_constructor ~apply:apply_arguments ~check:check_argument e ctx
        origin.first ~use:(Session.Written_use reference) ids arguments expected
  | _ ->
      Session.unsupported e origin.first
        "do notation whose operator is neither a function nor a constructor"

and do_step e ctx (origin : Parse.expr) statements result =
  (* Parenthesized operands preserve the block's grouping and prevent an
     operand from becoming an implicit argument or a postfix projection. *)
  let parenthesize (expr : Parse.expr) = { expr with form = Paren expr } in
  let explicit ?(arg_binders = []) (expr : Parse.expr) arg_checker =
    {
      Operators.arg_visibility = Core.Explicit;
      Operators.arg_name = None;
      Operators.arg_tree = Mixfix.Leaf (parenthesize expr);
      Operators.arg_binders;
      Operators.arg_checker;
    }
  in
  let result_value = function
    | Parse.Do_result value | Parse.Do_absurd { value; _ } -> value
  in
  let last = (result_value result).last in
  let continued rest : Parse.expr =
    match (rest, result) with
    | [], Parse.Do_result value -> value
    | [], Parse.Do_absurd { pattern; _ } ->
        { first = pattern.first; last; form = Do_continuation (rest, result) }
    | statement :: _, _ ->
        let first =
          match statement with
          | Parse.Do_then value -> value.first
          | Parse.Do_let (token, _) -> token
          | Parse.Do_bind { name; _ } -> name
          | Parse.Do_match { pattern; _ } -> pattern.first
        in
        { first; last; form = Do_continuation (rest, result) }
  in
  let matching rest (pattern : Parse.expr) alternatives =
    let clauses : Parse.lam_clause list =
      {
        patterns = [ pattern ];
        body = Some (continued rest);
        local_where = None;
      }
      :: alternatives
    in
    let clauses =
      List.map
        (fun (clause : Parse.lam_clause) ->
          { clause with patterns = List.map parenthesize clause.patterns })
        clauses
    in
    let lambda : Parse.expr =
      { first = pattern.first; last; form = Ext_lambda (None, clauses) }
    in
    explicit lambda None
  in
  let name, token, value, continuation =
    match (statements, result) with
    | [], Parse.Do_absurd { pattern; arrow; value } ->
        let lambda = { pattern with form = Parse.Absurd_lambda Explicit } in
        ("_>>=_", arrow, value, explicit lambda None)
    | [], Parse.Do_result _ | Parse.Do_let _ :: _, _ ->
        raise (Core.Internal "a do step must be an operator application")
    | Parse.Do_then value :: rest, _ ->
        ("_>>_", value.first, value, explicit (continued rest) None)
    | Parse.Do_bind { name; arrow; value } :: rest, _ ->
        let spelling = Operators.binder_spelling e name in
        let binder : Parse.expr = { first = name; last = name; form = Ident } in
        let continuation ctx expected =
          let names =
            [ (name, spelling, Core.Explicit, None, false, false, None, None) ]
          in
          let check_rest ctx expected =
            check_do e ctx origin rest result expected
          in
          check_lambda ~continuation:check_rest e ctx name names
            (result_value result) expected
        in
        ( "_>>=_",
          arrow,
          value,
          explicit ~arg_binders:[ binder ] binder (Some continuation) )
    | Parse.Do_match { pattern; arrow; value; alternatives } :: rest, _ ->
        ("_>>=_", arrow, value, matching rest pattern alternatives)
  in
  match Heads.head_of_name e ctx token name with
  | (Heads.Head_term _ | Heads.Head_constructors _) as head ->
      (head, [ explicit value None; continuation ])
  | _ ->
      Session.unsupported e token
        "do notation whose operator is neither a function nor a constructor"

and infer_lambda ?(shared = None) e ctx token names body =
  match names with
  | [] -> (
      (* Agda checks the body against a new metavariable, which inserts the
         trailing hidden and instance arguments of a name or application. *)
      let term, type_ = infer e ctx body in
      match body.form with
      | Parse.Ident | Parse.Raw_app _ -> Heads.insert_implicit e ctx term type_
      | _ -> (term, type_))
  | (name, spelling, visibility, annotation, irrelevant, erased, pattern, tactic)
    :: rest ->
      refuse_tactic e visibility tactic;
      Core.set_origin e.Session.core name;
      let domain, shared =
        match annotation with
        | Some annotation ->
            let domain =
              match shared with
              | Some (previous, domain) when previous == annotation -> domain
              | _ -> annotation_type e ctx annotation
            in
            (domain, share_annotation annotation domain rest)
        | None -> (Session.eval e ctx (Session.fresh_meta e ctx), None)
      in
      Sizes.require_inhabited_domain e ctx token domain;
      let binder =
        {
          (Core.explicit spelling) with
          Core.visibility;
          Core.irrelevant;
          Core.erased;
        }
      in
      let inner =
        Session.bind e ctx
          (if spelling = "_" then "" else spelling)
          binder domain
      in
      (* [λ {A = X} → …] binds [X] for the hidden argument named [A]. *)
      let binder, pattern =
        match pattern with
        | Some { Parse.form = Parse.Named (argument, _); _ } ->
            ({ binder with Core.name = Session.text e argument }, None)
        | _ -> (binder, pattern)
      in
      let body_term, body_type =
        match pattern with
        | None -> infer_lambda ~shared e inner token rest body
        | Some pattern ->
            if binder.irrelevant then
              Session.unsupported e name
                "an irrelevant pattern in a lambda binder";
            Binders.scoped_pattern ~lambda:true e inner pattern domain
              (fun inner -> infer_lambda ~shared e inner token rest body)
      in
      ( Core.Lam (binder, body_term),
        Core.VPi
          ( binder,
            domain,
            {
              Core.env = ctx.Context.env;
              Core.body = Session.quote e inner body_type;
            } ) )

and head_of_tree e ctx (tree : Parse.expr Mixfix.tree) =
  match tree with
  | Mixfix.Section_operand (origin, level) ->
      (Heads.head_of_local e ctx origin.last (ctx.Context.level - level - 1), [])
  | Mixfix.Leaf atom when Option.is_some (Heads.macro_entity e ctx atom) ->
      let term, type_, rest = e.Session.hooks.macro e ctx atom [] None in
      (Heads.Head_term (term, type_), List.map (Operators.argument_of e) rest)
  | Mixfix.Leaf atom -> (
      match Heads.head_of_atom e ctx atom with
      | Some head -> (head, [])
      | None ->
          let term, type_ = infer e ctx atom in
          (Heads.Head_term (term, type_), []))
  | Mixfix.Apply
      ( Mixfix.Leaf ({ form = Parse.Quote; _ } as keyword),
        Mixfix.Leaf name :: arguments )
    when Session.text e keyword.first = "quote" ->
      let literal, type_ = Heads.name_literal e ctx keyword.first name in
      ( Heads.Head_term (Core.Lit literal, type_),
        List.map (Operators.argument_of e) arguments )
  | Mixfix.Apply
      (Mixfix.Leaf ({ form = Parse.Quote; _ } as keyword), quoted :: arguments)
    when Session.text e keyword.first = "quoteTerm" ->
      (* Agda infers the quoted term, then reflects it. *)
      let outer = e.Session.quoted_patterns in
      e.quoted_patterns <- Some (Session.Ids.create 4);
      let reflected, term_type =
        Fun.protect
          ~finally:(fun () -> e.quoted_patterns <- outer)
          (fun () ->
            let term, type_ = infer_tree e ctx quoted in
            Quotation.quote_term e ctx keyword.first term type_)
      in
      ( Heads.Head_term (reflected, term_type),
        List.map (Operators.argument_of e) arguments )
  | Mixfix.Apply
      (Mixfix.Leaf ({ form = Parse.Quote; _ } as keyword), tactic :: arguments)
    when Session.text e keyword.first = "unquote" ->
      let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
      let term = e.hooks.unquote e ctx keyword.first tactic type_ in
      ( Heads.Head_term (term, type_),
        List.map (Operators.argument_of e) arguments )
  | Mixfix.Apply (Mixfix.Leaf atom, arguments)
    when Option.is_some (Heads.macro_entity e ctx atom) ->
      let term, type_, rest = e.hooks.macro e ctx atom arguments None in
      (Heads.Head_term (term, type_), List.map (Operators.argument_of e) rest)
  | Mixfix.Apply (head, arguments) ->
      let head, earlier = head_of_tree e ctx head in
      (head, earlier @ List.map (Operators.argument_of e) arguments)
  | Mixfix.Section_ends (name, left, right, arguments) ->
      (* Agda names the binders of a section [section]. *)
      let left_binder = Core.explicit "section"
      and right_binder = Core.explicit "section" in
      let left_type = Session.eval e ctx (Session.fresh_meta e ctx) in
      let left_ctx = Session.bind e ctx "" left_binder left_type in
      let right_type =
        Session.eval e left_ctx (Session.fresh_meta e left_ctx)
      in
      let inner = Session.bind e left_ctx "" right_binder right_type in
      let body, body_type =
        infer_tree e inner
          (Mixfix.Operator
             ( name,
               left,
               Operators.section_ends_operands ctx.level left right arguments ))
      in
      let codomain =
        Core.Pi
          ( right_binder,
            Session.quote e left_ctx right_type,
            Session.quote e inner body_type )
      in
      ( Heads.Head_term
          ( Core.Lam (left_binder, Core.Lam (right_binder, body)),
            Core.VPi
              ( left_binder,
                left_type,
                { Core.env = ctx.env; Core.body = codomain } ) ),
        [] )
  | Mixfix.Section_holes (name, origin, holes, arguments) ->
      (* [C [_≈_]]: bind the open holes from left to right. *)
      let binder = Core.explicit "section" in
      let domain = Session.eval e ctx (Session.fresh_meta e ctx) in
      let inner = Session.bind e ctx "" binder domain in
      let body, body_type =
        infer_tree e inner
          (Operators.section_first_hole ctx.level name origin holes arguments)
      in
      ( Heads.Head_term
          ( Core.Lam (binder, body),
            Core.VPi
              ( binder,
                domain,
                {
                  Core.env = ctx.env;
                  Core.body = Session.quote e inner body_type;
                } ) ),
        [] )
  | Mixfix.Section
      (((Mixfix.Before | Mixfix.Within _) as side), name, origin, arguments) ->
      (* [(_∙ e)] and [[ e ,_]]: bind the missing operand without bringing
         a source name into scope. As Agda, the binder is named [section]. *)
      let binder = Core.explicit "section" in
      let domain = Session.eval e ctx (Session.fresh_meta e ctx) in
      let inner = Session.bind e ctx "" binder domain in
      let body, body_type =
        infer_tree e inner
          (Mixfix.Operator
             ( name,
               origin,
               Operators.section_operands ctx.level side origin arguments ))
      in
      ( Heads.Head_term
          ( Core.Lam (binder, body),
            Core.VPi
              ( binder,
                domain,
                {
                  Core.env = ctx.env;
                  Core.body = Session.quote e inner body_type;
                } ) ),
        [] )
  | Mixfix.Operator (name, origin, arguments)
    when match Operators.notation_entry e ctx name origin with
         | Some { entity = Session.Notation _; _ } -> true
         | _ -> false -> (
      (* A notation from a [syntax] declaration: its target applied to the
         holes in the target's order, with the names in binder holes bound in
         the argument they belong to. A qualified one, as [x SR.≈⟨ p ⟩ y],
         is the notation of that module. *)
      match Operators.notation_entry e ctx name origin with
      | Some { entity = Session.Notation notation; _ } ->
          (* A plain delimiter may also belong to an operator with open
             holes. A qualified syntax declaration still needs every operand. *)
          if
            List.exists
              (function Mixfix.Section_operand _ -> true | _ -> false)
              arguments
          then
            Session.fail e origin.first
              "a notation can only be used with all of its parts";
          let holes = Array.of_list arguments in
          let binder index =
            if index = Session.anonymous_binder then
              {
                Parse.first = origin.first;
                last = origin.first;
                form = Underscore;
              }
            else
              match holes.(index) with
              | Mixfix.Leaf
                  ({ form = Parse.Ident | Parse.Underscore; _ } as atom :
                    Parse.expr)
                when atom.first = atom.last ->
                  atom
              | Mixfix.Leaf ({ form = Parse.Paren _; _ } as atom) -> atom
              | tree ->
                  Session.fail e
                    (Operators.tree_token e tree)
                    "this notation binds a variable here: a name is expected"
          in
          ( Heads.head_of_use e ctx origin.first notation.Session.target,
            List.map
              (fun (visibility, arg_name, binders, body) ->
                {
                  Operators.arg_visibility = Operators.visibility_of visibility;
                  Operators.arg_name;
                  Operators.arg_tree = holes.(body);
                  Operators.arg_binders = List.map binder binders;
                  Operators.arg_checker = None;
                })
              notation.plan )
      | _ -> raise (Core.Internal "not a notation"))
  | Mixfix.Operator (name, origin, arguments)
  | Mixfix.Section (Mixfix.After, name, origin, arguments) ->
      (* With the last operand missing, [(e ∙_)], this is the operator applied
         to the operands that are there. *)
      let head =
        if Operators.qualified_operator origin then
          match
            Option.bind (Session.qualifier e origin) (fun scope ->
                Scope.find scope name)
          with
          | Some entry -> Heads.head_of_use e ctx origin.first entry.entity
          | None -> Session.fail e origin.first ("not in scope: " ^ name)
        else Heads.head_of_name e ctx origin.first name
      in
      Session.note_parts e origin.first name;
      ( head,
        List.map
          (fun tree ->
            {
              Operators.arg_visibility = Core.Explicit;
              Operators.arg_name = None;
              Operators.arg_tree = tree;
              Operators.arg_binders = [];
              Operators.arg_checker = None;
            })
          arguments )

(* An argument in which a notation binds names: a function of them. *)
and check_argument e ctx (argument : Operators.argument) expected =
  match argument.Operators.arg_checker with
  | Some checker -> checker ctx expected
  | None -> check_written_argument e ctx argument expected

and check_written_argument e ctx (argument : Operators.argument) expected =
  match argument.Operators.arg_binders with
  | [] ->
      let first_meta = Core.meta_count e.Session.core in
      let checked =
        check_tree ~as_operand:true e ctx argument.arg_tree expected
      in
      (match
         empty_implicit_operand e ctx argument expected ~first_meta checked
       with
      | None -> ()
      | Some proof -> complete_empty_implicit e proof);
      checked
  | first :: _ as binders ->
      (* A syntax binder stands for an ordinary lambda, including a path
         lambda with both endpoint checks. Its body is already parsed. *)
      let names =
        List.map
          (fun (atom : Parse.expr) ->
            let spelling, pattern =
              match atom.form with
              | Parse.Paren inner -> ("_", Some inner)
              | Parse.Underscore -> ("_", None)
              | _ -> (Operators.binder_spelling e atom.first, None)
            in
            ( atom.first,
              spelling,
              Core.Explicit,
              None,
              false,
              false,
              pattern,
              None ))
          binders
      in
      let continuation ctx expected =
        check_tree ~as_operand:true e ctx argument.arg_tree expected
      in
      check_lambda ~continuation e ctx first.first names first expected

(* Agda checks [♯ e] against [∞ A] as a fresh definition by copatterns,
   [♭ (♯-n Γ) = e] over the context, in the mutual block of the definition
   being checked. Its clause is guarded by [♭], and [e] is not evaluated
   until the suspension is forced. *)
and delay e ctx token argument expected =
  let inf = Option.get (Session.builtin e "INFINITY") in
  let content =
    match Core.force e.Session.core expected with
    | Core.VDef (head, [ Core.EApp content; Core.EApp _ ]) when head = inf ->
        let content = Core.force_operand e.Session.core content in
        content
    | _ -> Session.unsupported e token "♯ where the type ∞ A is not known yet"
  in
  let body = check_argument e ctx argument content in
  e.auxiliaries <- e.auxiliaries + 1;
  let name = Printf.sprintf "♯-%d" e.auxiliaries in
  let rec bound count tree =
    if count = 0 then tree else bound (count - 1) (Core.Bind tree)
  in
  let prefix, (body, close_type, arguments) =
    match e.generalizing with
    | Some ({ Session.created = _ :: _; _ } as g) ->
        (g.Session.outer.level, e.hooks.capture_signature e ctx g body)
    | _ -> (ctx.Context.level, (body, Context.close ctx, []))
  in
  let arity = ctx.level + List.length arguments in
  let helper name type_ =
    Session.add_closed_function e name (close_type (Session.quote e ctx type_))
  in
  let forced = helper (name ^ "-♭") content in
  Session.install e forced (bound arity (Core.Body body));
  let delayed = helper name expected in
  Session.install e delayed
    (bound arity
       (Core.Copattern
          { record = inf; fields = Iarray.init 1 (fun _ -> forced) }));
  e.group <- (delayed, token) :: (forced, token) :: e.group;
  Session.signature_reference e ctx delayed prefix arguments

(* After SHARP is bound, [♯_] is the only constructor that a scope names as
   a global. *)
and is_sharp e id =
  match (Core.global e.Session.core id).Core.definition with
  | Core.Constructor _ -> true
  | _ -> false

and infer_tree ?(defer_constructor = false) e ctx tree =
  Instances.postponing e @@ fun () ->
  infer_tree_now ~defer_constructor e ctx tree

and infer_tree_now ~defer_constructor e ctx tree =
  let token = Operators.tree_token e tree in
  let head, arguments = head_of_tree e ctx tree in
  match head with
  | Heads.Head_term (Core.Def id, _) when is_sharp e id ->
      Session.unsupported e token "♯ where the type ∞ A is not known yet"
  | Heads.Head_term (term, type_) ->
      let ((term, _) as result) =
        apply_arguments e ctx token term type_ arguments
      in
      check_kan_application e ctx token term;
      result
  | Heads.Head_constructors (ids, reference) -> (
      let choice =
        match ids with
        | [ id ] -> Some id
        | _ -> Heads.constructor_from_arguments e ctx ids arguments
      in
      match choice with
      | Some id ->
          Session.note_global e reference id;
          Session.warn_constructor_use e (Session.Written_use reference) ids id;
          let type_, arguments =
            Heads.constructor_fields ~check:check_argument e ctx id [] arguments
          in
          apply_arguments e ctx token (Core.Con id) type_ arguments
      | None
        when (defer_constructor || e.Session.defer_local_types)
             && arguments <> [] ->
          (* A later use of the local or with-bound value can fix its type. *)
          let expected = Session.eval e ctx (Session.fresh_meta e ctx) in
          let term =
            Heads.postpone_constructor e ctx token
              ~head:(Session.Direct_constructor (Session.Written_use reference))
              ids arguments expected
          in
          (term, expected)
      | None ->
          Session.fail e token
            "ambiguous constructor: its datatype cannot be inferred here")
  | Heads.Head_sort universe ->
      Heads.sort_application ~check:check_tree e ctx token universe arguments
  | Heads.Head_synonym (synonym, reference) ->
      Synonym_terms.infer_synonym ~apply:apply_arguments ~check:check_argument e
        ctx tree ~reference synonym arguments
  | Heads.Head_projections candidates ->
      let term, type_, arguments =
        projection_head e ctx token candidates arguments None
      in
      apply_arguments e ctx token term type_ arguments

(* The candidate an overloaded projection stands for, as Agda's
   [inferOrCheckProjApp] chooses it: by the type of the first visible
   argument, which is inferred once and then passed on as checked, or
   without one by the expected type. *)
and projection_head e ctx token candidates arguments expected =
  let rec split before = function
    | [] -> None
    | ({ Operators.arg_visibility = Core.Explicit; _ } as principal) :: after ->
        Some (List.rev before, principal, after)
    | argument :: after -> split (argument :: before) after
  in
  let projection chosen =
    match Heads.head_of_use e ctx token chosen with
    | Heads.Head_term (term, type_) -> (term, type_)
    | _ -> raise (Core.Internal "an overloaded projection names a definition")
  in
  match (split [] arguments, expected) with
  | None, Some expected ->
      let term, type_ =
        projection
          (Heads.projection_for_expected e ctx token candidates expected)
      in
      (term, type_, arguments)
  | None, None ->
      Heads.refuse_projection e token "it is not applied to a visible argument"
  | Some (before, principal, after), _ -> (
      if
        principal.Operators.arg_binders <> []
        || Option.is_some principal.arg_checker
      then
        Heads.refuse_projection e token
          "the type of its principal argument cannot be inferred";
      let principal_token = Operators.tree_token e principal.arg_tree in
      let term, type_ = infer_tree e ctx principal.arg_tree in
      let term, type_ = Heads.insert_implicit e ctx term type_ in
      let record = Heads.principal_record e ctx token type_ in
      let chosen = Heads.projection_for_record e token candidates record in
      let fn, domain = projection chosen in
      match
        Heads.instance_projection ~check:check_argument e ctx token chosen
          domain term type_ before
      with
      | Some (term, type_) -> (term, type_, after)
      | None ->
          let checked =
            {
              principal with
              Operators.arg_checker =
                Some
                  (fun ctx expected ->
                    Sizes.subtype e ctx principal_token type_ expected;
                    term);
            }
          in
          (fn, domain, before @ (checked :: after)))

and select_postfix_projection e ctx (field : Parse.expr) candidates term type_ =
  let record = Heads.principal_record e ctx field.first type_ in
  let chosen = Heads.projection_for_record e field.first candidates record in
  Session.warn_entity_use e field.first chosen;
  Session.note_entity e field.last chosen;
  match chosen with
  | Session.Global { id; _ } when Session.Ids.mem e.Session.session.fields id ->
      Heads.postfix_projection e ctx field.first term type_ id
  | chosen -> (
      match Heads.head_of_entity ~last:field.last e ctx field.first chosen with
      | Heads.Head_term (projection, projection_type) -> (
          match
            Heads.instance_projection ~check:check_argument e ctx field.first
              chosen projection_type term type_ []
          with
          | Some projected -> projected
          | None ->
              let record =
                {
                  Operators.arg_visibility = Core.Explicit;
                  Operators.arg_name = None;
                  Operators.arg_tree = Mixfix.Leaf field;
                  Operators.arg_binders = [];
                  Operators.arg_checker =
                    Some
                      (fun ctx expected ->
                        Session.unify e ctx field.first type_ expected;
                        term);
                }
              in
              apply_arguments e ctx field.first projection projection_type
                [ record ])
      | _ -> raise (Core.Internal "an overloaded projection names a definition")
      )

and postpone_projection e ctx (field : Parse.expr) candidates receiver
    receiver_type =
  Core.set_origin e.Session.core field.first;
  let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
  let constructor_meta = Core.meta_count e.core in
  let term = Metas.typed_meta e ctx field.first type_ in
  e.constructor_obligations <-
    {
      Session.constructor_ctx = ctx;
      constructor_meta;
      constructor_placeholder = Session.eval e ctx term;
      constructor_type = type_;
      constructor_token = field.first;
      constructor_candidates = [];
      constructor_operands =
        Session.Postponed_projection
          {
            projection_receiver = receiver;
            projection_receiver_type = receiver_type;
            projection_candidates = candidates;
            projection_last = field.last;
            projection_erasing = e.erasing;
            projection_compile_time = e.compile_time;
          };
    }
    :: e.constructor_obligations;
  (term, type_)

and apply_arguments e ctx token term type_ arguments =
  let uses = Core.telescope_uses type_ arguments in
  apply_with_instances e ctx token uses [] term type_ arguments

and apply_with_instances e ctx token uses pending term type_ arguments =
  match arguments with
  | [] ->
      List.iter
        (fun (token, binder, domain, meta) ->
          ignore (Instances.resolve_binder ~meta e ctx token binder domain))
        (List.rev pending);
      (term, type_)
  | {
      Operators.arg_visibility = Core.Explicit;
      Operators.arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ };
      _;
    }
    :: rest
    when Option.is_some (Session.overloaded_field e ctx field) ->
      (* [r .π] with an overloaded [π] is [π r]: the type of [r] chooses. *)
      let term, type_ = Heads.insert_implicit e ctx term type_ in
      let candidates = Option.get (Session.overloaded_field e ctx field) in
      let term, type_ =
        match type_ with
        | Core.VFlex _
          when List.for_all
                 (function
                   | Session.Global { id; _ } ->
                       Session.Ids.mem e.Session.session.fields id
                       && not
                            (Session.Ids.mem e.session.irrelevant id
                            || Session.Ids.mem e.session.erased id)
                   | _ -> false)
                 candidates ->
            postpone_projection e ctx field candidates term type_
        | _ -> select_postfix_projection e ctx field candidates term type_
      in
      apply_with_instances e ctx token uses pending term type_ rest
  | {
      Operators.arg_visibility = Core.Explicit;
      Operators.arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ };
      _;
    }
    :: rest
    when Session.field_of e ctx field <> None ->
      (* [r .π] is the field [π] of [r]. *)
      let term, type_ = Heads.insert_implicit e ctx term type_ in
      let projection, entity = Option.get (Session.field_of e ctx field) in
      Session.note_global e field.last projection;
      Heads.check_alias_use ~last:field.last e field.first entity;
      Session.warn_named_use e field.first projection;
      let term, type_ =
        Heads.postfix_projection e ctx field.first term type_ projection
      in
      apply_with_instances e ctx token uses pending term type_ rest
  | {
      Operators.arg_visibility = Core.Explicit;
      Operators.arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ };
      _;
    }
    :: rest
    when Option.is_some (Session.copied_field e ctx field) ->
      (* [r .π] supplies the record with the visibility of the copied
         projection. In particular, [open R {{...}}] makes it [π {{r}}]. *)
      let id, prefix = Option.get (Session.copied_field e ctx field) in
      let term, type_ = Heads.insert_implicit e ctx term type_ in
      let projection, projection_type = infer e ctx field in
      let record =
        {
          Operators.arg_visibility = Session.copied_field_visibility e id prefix;
          Operators.arg_name = None;
          Operators.arg_tree = Mixfix.Leaf field;
          Operators.arg_binders = [];
          Operators.arg_checker =
            Some
              (fun ctx expected ->
                Session.unify e ctx field.first type_ expected;
                term);
        }
      in
      let term, type_ =
        apply_arguments e ctx field.first projection projection_type [ record ]
      in
      apply_with_instances e ctx token uses pending term type_ rest
  | argument :: rest -> (
      let argument_token = Operators.tree_token e argument.Operators.arg_tree in
      match Core.force e.core type_ with
      | Core.VPi (binder, domain, closure) ->
          let matches =
            binder.Core.visibility = argument.arg_visibility
            &&
            match argument.arg_name with
            | None -> true
            | Some name -> String.equal name binder.name
          in
          if matches && binder.irrelevant then (
            (* Keep checked evidence with the erased argument so conversion
               can use it to fill an irrelevant underscore. *)
            e.erasing <- e.erasing + 1;
            let proof =
              Session.erased_position e binder.erased (fun () ->
                  check_argument e ctx argument domain)
            in
            e.erasing <- e.erasing - 1;
            let erased = Core.App (Core.Def Core.erased, proof) in
            let argument_value =
              if Core.uses_argument uses closure.Core.body then
                Session.eval e ctx erased
              else Core.VDef (Core.erased, [])
            in
            apply_with_instances e ctx token uses pending
              (Core.App (term, erased))
              (Core.instantiate e.core closure argument_value)
              rest)
          else if matches then (
            let first_meta = Core.meta_count e.core in
            let value =
              Session.erased_position e binder.erased (fun () ->
                  check_argument e ctx argument domain)
            in
            let empty_implicit =
              empty_implicit_operand e ctx argument domain ~first_meta value
            in
            (* Check the operand first. Its inferred family may now ignore
               the value, even when the written codomain mentions it. *)
            let argument_value =
              if Core.codomain_needs_argument ?uses e.core closure then
                Session.argument_value e ctx value
              else Core.VDef (Core.erased, [])
            in
            let applied = Core.App (term, value) in
            let output = Core.instantiate e.core closure argument_value in
            match (empty_implicit, rest) with
            | None, _ | Some _, [] ->
                apply_with_instances e ctx token uses pending applied output
                  rest
            | Some proof, _ :: _ ->
                (* A following operand can determine the environment of this
                   proof. Keep the pending check within this application. *)
                let depth = Core.depth e.core in
                Core.enter e.core;
                Fun.protect
                  ~finally:(fun () -> Core.restore_depth e.core depth)
                  (fun () ->
                    let checked =
                      apply_with_instances e ctx token uses pending applied
                        output rest
                    in
                    Metas.retry_equations e;
                    complete_empty_implicit e proof;
                    checked))
          else if binder.visibility = Core.Implicit && binder.irrelevant then (
            Core.set_origin e.core token;
            let evidence =
              Metas.irrelevant_meta e ctx token ~erased:binder.erased domain
            in
            apply_with_instances e ctx token uses pending
              (Core.App (term, evidence))
              (Core.instantiate e.core closure (Session.eval e ctx evidence))
              arguments)
          else if binder.visibility = Core.Implicit then (
            Core.set_origin e.core token;
            let meta = Metas.omitted_meta e ctx token binder closure domain in
            apply_with_instances e ctx token uses pending
              (Core.App (term, meta))
              (Core.instantiate e.core closure (Session.eval e ctx meta))
              arguments)
          else if binder.visibility = Core.Instance && binder.irrelevant then
            (* The value is erased, but its type can depend on operands that
               come later. Require evidence after checking those operands. *)
            let evidence = Instances.irrelevant_evidence e ctx argument_token in
            let argument = Core.App (Core.Def Core.erased, evidence) in
            apply_with_instances e ctx token uses
              ((argument_token, binder, domain, evidence) :: pending)
              (Core.App (term, argument))
              (Core.instantiate e.core closure (Session.eval e ctx argument))
              arguments
          else if binder.visibility = Core.Instance then
            let term, type_ =
              Heads.insert_instance e ctx argument_token term binder domain
                closure
            in
            apply_with_instances e ctx token uses pending term type_ arguments
          else Session.fail e argument_token "unexpected hidden argument"
      | Core.VFlex (meta, _)
        when argument.arg_visibility = Core.Explicit
             && Options.cubical e.options <> `None
             && List.exists
                  (fun obligation ->
                    Core.tick e.core;
                    obligation.Session.constructor_meta = meta
                    &&
                    match obligation.constructor_operands with
                    | Session.Postponed_lambda _ -> true
                    | _ -> false)
                  e.constructor_obligations
             && Metas.settle_constructors e
             && Core.meta_solved e.core meta ->
          (* Later operands may have fixed the domain of a delayed motive.
             Its result can be a path, so inspect the checked motive before
             committing to a Pi for the next argument. *)
          apply_with_instances e ctx token uses pending term type_ arguments
      (* An earlier equation can determine that the result at a
         point is itself a path. Retry it before refining to a Pi. *)
      | Core.VFlex (meta, _)
        when argument.arg_visibility = Core.Explicit
             && Options.cubical e.options <> `None
             && (match Core.spine_view [] term with
                | Core.Def id, _ -> Session.builtin e "PATHAPPLY" = Some id
                | _ -> false)
             && Core.postponed e.core <> []
             &&
             (Metas.retry_equations e;
              Core.meta_solved e.core meta) ->
          apply_with_instances e ctx token uses pending term type_ arguments
      | Core.VFlex (meta, _)
        when argument.arg_visibility <> Core.Explicit
             && argument.arg_name <> None
             && (match term with Core.Var _ -> true | _ -> false)
             && Core.postponed e.core <> []
             &&
             (Metas.settle_pending ~defer:true e;
              Core.meta_solved e.core meta) ->
          (* The action of a do bind can determine the hidden telescope of
             its result only after the monad instances agree. Lookup needs
             the actual binder names. Retry only after solving the head. *)
          apply_with_instances e ctx token uses pending term type_ arguments
      | Core.VFlex _ as flexible
        when argument.arg_visibility = Core.Explicit
             || argument.arg_visibility = Core.Implicit
                && argument.arg_name = None && argument.arg_binders = []
                && argument.arg_checker = None
                && match term with Core.Var _ -> true | _ -> false -> (
          (* For [λ f → f {x}], keep the written visibility in the guarded
             equation. Another constraint must still determine the type of
             [f]. Named arguments need the actual telescope for lookup. *)
          let binder =
            {
              (Core.explicit "_") with
              Core.visibility = argument.arg_visibility;
            }
          in
          match
            Metas.refine_to_function ~guard:true e ctx argument_token binder
              flexible
          with
          | Some type_ ->
              apply_with_instances e ctx token uses pending term type_ arguments
          | None -> not_a_function e ctx argument_token flexible)
      | other
        when argument.arg_visibility = Core.Explicit
             && argument.arg_name = None
             && Session.path_type e other <> None ->
          (* [p r] for [p : PathP A x y] is [p @ r : A r]. *)
          let level, family, x, y = Option.get (Session.path_type e other) in
          let point =
            check_argument e ctx argument (Session.interval_type e token)
          in
          let quoted value = Session.quote e ctx value in
          let term =
            Session.path_application e argument_token
              (quoted level, quoted family, quoted x, quoted y)
              term point
          in
          apply_with_instances e ctx token uses pending term
            (Core.apply e.core family (Session.eval e ctx point))
            rest
      | Core.VBlocked (_, _, blocker)
        when blocker >= 0 && Instances.resolve_blocker e blocker ->
          apply_with_instances e ctx token uses pending term type_ arguments
      | other -> not_a_function e ctx argument_token other)

and not_a_function e ctx token type_ =
  Session.fail e token
    (Printf.sprintf "%s is not a function type, but it is applied"
       (Session.show e ctx type_))

and check_tree ?(as_operand = false) e ctx (tree : Parse.expr Mixfix.tree)
    expected =
  Instances.postponing e @@ fun () ->
  match tree with
  | Mixfix.Apply (Mixfix.Leaf ({ form = Parse.Quote; _ } as keyword), [ tactic ])
    when Session.text e keyword.first = "unquote"
         &&
         match Core.force e.Session.core expected with
         | Core.VPi (binder, _, _) -> binder.Core.visibility = Core.Explicit
         | _ -> true ->
      e.hooks.unquote e ctx keyword.first tactic expected
  (* A macro is checked as [unquote] of its application, against the type
     when it takes no more arguments. *)
  | (Mixfix.Leaf atom | Mixfix.Apply (Mixfix.Leaf atom, _))
    when Option.is_some (Heads.macro_entity e ctx atom)
         &&
         match Core.force e.core expected with
         | Core.VPi (binder, _, _) -> binder.Core.visibility = Core.Explicit
         | _ -> true -> (
      let arguments =
        match tree with Mixfix.Apply (_, arguments) -> arguments | _ -> []
      in
      match e.hooks.macro e ctx atom arguments (Some expected) with
      | term, _, [] -> term
      | term, type_, rest ->
          let term, type_ =
            apply_arguments e ctx atom.first term type_
              (List.map (Operators.argument_of e) rest)
          in
          Heads.check_implicit e ctx atom.first term type_ expected)
  | Mixfix.Leaf atom
    when match atom.form with Parse.Ident -> false | _ -> true ->
      check e ctx atom expected
  | _ -> (
      match Core.force e.core expected with
      | Core.VPi (binder, domain, closure)
        when binder.Core.visibility <> Core.Explicit -> (
          let term =
            match tree with
            | (Mixfix.Leaf _ | Mixfix.Section_operand _)
              when as_operand
                   && binder.visibility = Core.Implicit
                   && relation_on_hidden_variables e ctx expected -> (
                let head =
                  match tree with
                  | Mixfix.Leaf atom -> Heads.head_of_atom e ctx atom
                  | Mixfix.Section_operand (origin, level) ->
                      Some
                        (Heads.head_of_local e ctx origin.last
                           (ctx.Context.level - level - 1))
                  | _ -> None
                in
                match head with
                | Some (Heads.Head_term (term, type_)) -> (
                    match Core.force e.core type_ with
                    | Core.VPi (given, _, _)
                      when given.Core.visibility = binder.visibility
                           && given.irrelevant = binder.irrelevant ->
                        if Core.try_equate e.core ctx.level type_ expected then
                          Some term
                        else
                          specialize_relation e ctx
                            (Operators.tree_token e tree)
                            term type_ expected
                    | _ -> None)
                | _ -> None)
            | _ -> None
          in
          match term with
          | Some term -> term
          | None -> (
              let inner = Session.bind e ctx "" binder domain in
              let body =
                check_tree e inner tree
                  (Core.instantiate e.core closure
                     (Core.VRigid (ctx.level, [])))
              in
              (* A local witness can solve an irrelevant goal when it stays
                 visible under erasure. Contract only after ordinary checking
                 has determined the hidden argument to be this very binder. *)
              match body with
              | Core.App (Core.Var index, argument)
                when e.erasing <> 0 && as_operand
                     && binder.visibility = Core.Implicit
                     && index > 0
                     && (match
                           Core.force e.core (Session.eval e inner argument)
                         with
                        | Core.VRigid (slot, []) -> slot = ctx.level
                        | _ -> false)
                     && Core.convertible e.core ctx.level
                          (List.nth ctx.types (index - 1))
                          expected ->
                  Core.Var (index - 1)
              | _ -> Core.Lam (binder, body)))
      | Core.VPi (left_binder, left_type, left_body)
        when match tree with Mixfix.Section_ends _ -> true | _ -> false -> (
          match tree with
          | Mixfix.Section_ends (name, left, right, arguments) -> (
              let left_binder = { left_binder with Core.name = "section" } in
              let left_ctx = Session.bind e ctx "" left_binder left_type in
              let target =
                Core.instantiate e.core left_body (Core.VRigid (ctx.level, []))
              in
              match Core.force e.core target with
              | Core.VPi (right_binder, right_type, right_body)
                when right_binder.Core.visibility = Core.Explicit ->
                  let right_binder =
                    { right_binder with Core.name = "section" }
                  in
                  let inner =
                    Session.bind e left_ctx "" right_binder right_type
                  in
                  let expected =
                    Core.instantiate e.core right_body
                      (Core.VRigid (left_ctx.Context.level, []))
                  in
                  let operands =
                    Operators.section_ends_operands ctx.level left right
                      arguments
                  in
                  Core.Lam
                    ( left_binder,
                      Core.Lam
                        ( right_binder,
                          check_tree e inner
                            (Mixfix.Operator (name, left, operands))
                            expected ) )
              | _ ->
                  Session.fail e right.first
                    "this operator section needs a second explicit argument")
          | _ -> raise (Core.Internal "not an operator section"))
      | Core.VPi (binder, domain, closure)
        when match tree with Mixfix.Section_holes _ -> true | _ -> false -> (
          match tree with
          | Mixfix.Section_holes (name, origin, holes, arguments) ->
              let binder = { binder with Core.name = "section" } in
              let inner = Session.bind e ctx "" binder domain in
              Core.Lam
                ( binder,
                  check_tree e inner
                    (Operators.section_first_hole ctx.level name origin holes
                       arguments)
                    (Core.instantiate e.core closure
                       (Core.VRigid (ctx.level, []))) )
          | _ -> raise (Core.Internal "not a section"))
      | Core.VPi (binder, domain, closure)
        when match tree with Mixfix.Section _ -> true | _ -> false -> (
          (* The expected type gives the type of the missing operand, and
             its result type chooses between overloaded constructors.
             In [f ∘_] a hidden binder in that result must scope over the
             application of the missing operand as well. *)
          match tree with
          | Mixfix.Section (side, name, origin, arguments) ->
              let binder = { binder with Core.name = "section" } in
              let inner = Session.bind e ctx "" binder domain in
              Core.Lam
                ( binder,
                  check_tree e inner
                    (Mixfix.Operator
                       ( name,
                         origin,
                         Operators.section_operands ctx.level side origin
                           arguments ))
                    (Core.instantiate e.core closure
                       (Core.VRigid (ctx.level, []))) )
          | _ -> raise (Core.Internal "not a section"))
      | reduced ->
          let tree = grouped_application e ctx tree reduced in
          let token = Operators.tree_token e tree in
          let head, arguments = head_of_tree e ctx tree in
          let expected =
            match head with
            | Heads.Head_term _ -> Heads.comparison_family e expected reduced
            | _ -> reduced
          in
          check_application_head e ctx tree token head arguments expected)

(* For [equivFun (f x y)] and [equivFun (g x)] the already checked
   equivalence supplies its carriers without constructing type holes.
   Keep the operand check against the instantiated domain, including
   on a failed telescope comparison. No candidate enters the solver. *)
and prepare_equivalence e ctx term type_ arguments =
  let ordinary () = #(term, type_, arguments, None) in
  match (term, arguments) with
  | ( Core.Def id,
      ({
         Operators.arg_visibility = Core.Explicit;
         Operators.arg_name = None;
         Operators.arg_checker = None;
         Operators.arg_binders = [];
         Operators.arg_tree = Mixfix.Leaf { form = Parse.Paren expr; _ };
       } as operand)
      :: rest )
    when Options.cubical e.Session.options <> `None
         && (not
               (Options.erasure e.options || Sizes.active e
               || Core.rewriting_active e.core))
         && e.core.operand_capture = None
         && e.generalizing = None
         && (Session.builtin e "EQUIVFUN" = Some id
            || inverse_section e ctx type_) -> (
      let tree = Operators.tree_of e ctx expr in
      let prepare origin head ty prefix last captured =
        let fn, ty = apply_arguments e ctx origin head ty prefix in
        match Core.force e.core ty with
        | Core.VPi
            ( {
                Core.visibility = Core.Explicit;
                Core.irrelevant = false;
                Core.erased = false;
                _;
              },
              domain,
              ({
                 Core.body =
                   Core.App
                     (Core.App (Core.App (Core.App (Core.Def eq, l), r), a), b);
                 _;
               } as closure) )
          when Session.builtin e "EQUIV" = Some eq ->
            let arg = check_argument e ctx last domain in
            let app = Core.App (fn, arg) in
            let value = Session.eval e ctx arg in
            let actual = Core.instantiate e.core closure value in
            check_kan_application e ctx origin app;
            let raw =
              match captured with
              | Some vars -> arg :: vars
              | None -> List.rev (snd (Core.spine_view [] app))
            in
            let term, type_, witness =
              match
                supply_carriers e ctx term type_ raw
                  ({ Core.operand_raw = value } :: closure.Core.env)
                  eq
                  (Session.builtin e "EQUIVFUN" <> Some id)
                  [ l; r; a; b ]
              with
              | Some (applied, ty) -> (applied, ty, Some (arg, value, domain))
              | None -> (term, type_, None)
            in
            let check ctx expected =
              Heads.check_implicit e ctx origin app actual expected
            in
            #( term,
               type_,
               { operand with Operators.arg_checker = Some check } :: rest,
               witness )
        | _ -> ordinary ()
      in
      match tree with
      | Mixfix.Apply
          ( Mixfix.Leaf ({ form = Parse.Ident; first; last } as atom),
            (([ _ ] | [ _; _ ]) as args) )
        when first = last && Option.is_none (Heads.macro_entity e ctx atom) -> (
          let written = List.map (Operators.argument_of e) args in
          if not (List.for_all explicit_operand written) then ordinary ()
          else
            let index = Context.lookup ctx (Session.text e first) in
            match (index, written) with
            | -1, [ x; y ] -> (
                match Session.find_entity e atom with
                | Some (Session.Global { id; prefix = 0; _ })
                  when equivalence_result e
                         (Core.global e.core id).Core.type_value -> (
                    match Heads.head_of_atom e ctx atom with
                    | Some (Heads.Head_term ((Core.Def found as head), ty))
                      when found = id ->
                        prepare first head ty [ x ] y None
                    | _ -> ordinary ())
                | _ -> ordinary ())
            | i, [ x ] when i >= 0 -> (
                match List.nth ctx.Context.types i with
                | Core.VPi
                    ( {
                        Core.visibility = Core.Explicit;
                        Core.irrelevant = false;
                        Core.erased = false;
                        _;
                      },
                      _,
                      { Core.body; Core.env } ) as ty
                  when List.compare_length_with env 32 <= 0
                       && carrier_template e (List.length env + 1) body -> (
                    match rigid_substitution e.core ctx env with
                    | Some vars ->
                        Heads.relevant_use e ctx first i;
                        prepare first (Core.Var i) ty [] x (Some vars)
                    | None -> ordinary ())
                | _ -> ordinary ())
            | _ -> ordinary ())
      | _ -> ordinary ())
  | _ -> ordinary ()

(* Check a projected proof once. If the middle object is unavailable,
   keep the proof and let ordinary implicit insertion handle the call. *)
and prepare_first e ctx relation width first =
  let miss () = (first, None) in
  match first.Operators.arg_tree with
  | Mixfix.Leaf { form = Parse.Paren expr; _ } -> (
      match global_application e ctx expr with
      | Some
          ( atom,
            id,
            ([
               _;
               _;
               {
                 Operators.arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ };
                 _;
               };
             ] as args) )
        when (match
                (Session.field_of e ctx field, Session.builtin e "SIGMA")
              with
             | Some (projection, _), Some sigma ->
                 Session.Ids.find_opt e.Session.session.fields projection
                 = Some (sigma, 1)
             | _ -> false)
             && (Session.builtin e "EQUIVFUN" = Some id
                || inverse_section e ctx (Core.global e.core id).Core.type_value
                ) -> (
          match Heads.head_of_atom e ctx atom with
          | Some (Heads.Head_term ((Core.Def found as head), ty))
            when found = id -> (
              let #(term, ty, args, witness) =
                prepare_equivalence e ctx head ty args
              in
              match args with
              | [ left; right; field ] ->
                  let token = atom.first in
                  let term, ty =
                    apply_arguments e ctx token term ty [ left; right ]
                  in
                  let hint =
                    Option.bind witness (proof_middle e relation width ty)
                  in
                  let term, ty =
                    apply_arguments e ctx token term ty [ field ]
                  in
                  check_kan_application e ctx token term;
                  let check ctx expected =
                    Heads.check_implicit e ctx token term ty expected
                  in
                  ({ first with Operators.arg_checker = Some check }, hint)
              | _ -> miss ())
          | _ -> miss ())
      | _ -> miss ())
  | _ -> miss ()

and with_composition e ctx term arguments =
  match arguments with
  | [
   proof;
   ({ Operators.arg_tree = Mixfix.Leaf { form = Parse.Paren expr; _ }; _ } as
    arg);
  ]
    when explicit_operand arg -> (
      match endpoints e term with
      | None -> arguments
      | Some (relation, width, params) -> (
          match global_application e ctx expr with
          | Some (atom, id, [ p; q ])
            when composition_signature relation width
                   (Core.global e.Session.core id).Core.type_ ->
              let check actual expected =
                let ordinary () =
                  check_written_argument e actual arg expected
                in
                if actual != ctx then ordinary ()
                else
                  match Heads.head_of_atom e ctx atom with
                  | Some (Heads.Head_term ((Core.Def found as fn), ty))
                    when found = id ->
                      let p, middle = prepare_first e ctx relation width p in
                      let supplied =
                        Option.bind middle
                          (apply_objects e ctx fn ty relation width params)
                      in
                      let fn, ty = Option.value supplied ~default:(fn, ty) in
                      let result =
                        Heads.check_application ~check:check_argument
                          ~apply:apply_arguments e ctx atom.first fn ty [ p; q ]
                          expected
                      in
                      check_kan_application e ctx atom.first result;
                      result
                  | _ -> ordinary ()
              in
              [ proof; { arg with Operators.arg_checker = Some check } ]
          | _ -> arguments))
  | _ -> arguments

(* A local relation can have a type computed by an earlier clause of
   the function being checked. Propose a nondependent telescope only for
   a short spine of explicit local variables and a known sort. Recheck the
   arguments normally. The full telescope must convert at group closure.
   Nesting is one while compiling the outermost definition's clauses. *)
and pending_relation e ctx token type_ arguments expected =
  let core = e.Session.core in
  match (Core.force core type_, e.pending) with
  | (Core.VBlocked (id, _, blocker) as blocked), [ (owner, _) ]
    when id = owner
         && blocker = Core.undefined id
         && e.nesting = 1
         && core.operand_capture = None
         && Options.cubical e.options = `None
         && (not (Core.rewriting_active core || Options.erasure e.options))
         && List.compare_length_with arguments 8 <= 0 -> (
      let rec telescope level = function
        | [] -> Some (Core.quote core level expected)
        | {
            Operators.arg_visibility = Core.Explicit;
            arg_name = None;
            arg_binders = [];
            arg_checker = None;
            arg_tree = Mixfix.Leaf { form = Parse.Ident; first; last };
          }
          :: rest
          when first = last ->
            let index = Context.lookup ctx (Session.text e first) in
            if index < 0 then None
            else
              Option.map
                (fun body ->
                  let domain = List.nth ctx.Context.types index in
                  Core.Pi (Core.explicit "_", Core.quote core level domain, body))
                (telescope (level + 1) rest)
        | _ -> None
      in
      match telescope ctx.Context.level arguments with
      | Some pi ->
          let demand = Session.eval e ctx pi in
          Session.unify e ctx token blocked demand;
          demand
      | None -> type_)
  | _ -> type_

and check_application_head e ctx tree token head arguments expected =
  match head with
  | Heads.Head_term (Core.Def id, _) when is_sharp e id -> (
      match arguments with
      | [
       ({
          Operators.arg_visibility = Core.Explicit;
          Operators.arg_name = None;
          _;
        } as argument);
      ] ->
          delay e ctx token argument expected
      | _ ->
          Session.unsupported e token "♯ without exactly one explicit argument")
  | Heads.Head_constructors (ids, reference) ->
      Heads.check_constructor ~apply:apply_arguments ~check:check_argument e ctx
        token ~use:(Session.Written_use reference) ids arguments expected
  | Heads.Head_term (term, type_) ->
      (* [inS] returns a subtype whose partial element depends on the
         argument. Its carrier is already known from an expected [Sub].
         In particular a lambda at a path carrier must bind an interval
         and check the endpoints, even before the face is compared. *)
      let term, type_ =
        match (term, arguments, expected) with
        | Core.Var _, _ :: _, Core.VSort (Core.VUniverse _) ->
            (term, pending_relation e ctx token type_ arguments expected)
        | ( Core.Def id,
            [
              { Operators.arg_visibility = Core.Explicit; _ };
              { Operators.arg_visibility = Core.Explicit; _ };
            ],
            Core.VDef (data, _) )
          when Options.cubical e.Session.options <> `None
               && Session.builtin e "primHComp" = Some id
               && Option.is_some (Session.datatype_of e data) -> (
            (* Check the sides of a saturated homogeneous composition at
               the known result carrier. In a dependent pair its first
               component can then determine a Glue type for the second
               component before the face variables go out of scope. *)
            match
              Option.map (Core.force e.core) (Session.type_of e ctx expected)
            with
            | Some (Core.VSort (Core.VUniverse level)) ->
                List.fold_left
                  (fun (term, type_) value ->
                    ( Core.App (term, Session.quote e ctx value),
                      Session.instantiate_pi e type_ value ))
                  (term, type_) [ level; expected ]
            | _ -> (term, type_))
        | ( Core.Def id,
            [
              {
                Operators.arg_visibility = Core.Explicit;
                Operators.arg_tree = side;
                _;
              };
              { Operators.arg_visibility = Core.Explicit; _ };
            ],
            Core.VDef
              ( glue,
                [
                  Core.EApp equiv;
                  Core.EApp family;
                  Core.EApp face;
                  Core.EApp base;
                  Core.EApp lt;
                  Core.EApp la;
                ] ) )
          when Options.cubical e.options <> `None
               && Session.builtin e "prim^glue" = Some id
               && (match side with
                  | Mixfix.Leaf expr -> not (unannotated_lambda expr)
                  | _ -> true)
               &&
               match (Core.global e.core glue).Core.definition with
               | Core.Primitive (Core.Kan (Core.Glue_type _, _)) -> true
               | _ -> false ->
            (* A system or a typed side can determine its extent. A plain
               lambda may leave the face unsolved and needs ordinary
               inference, even with a known result type. *)
            let equiv = Core.force_operand e.Session.core equiv in
            let family = Core.force_operand e.Session.core family in
            let face = Core.force_operand e.Session.core face in
            let base = Core.force_operand e.Session.core base in
            let lt = Core.force_operand e.Session.core lt in
            let la = Core.force_operand e.Session.core la in
            List.fold_left
              (fun (term, type_) value ->
                ( Core.App (term, Session.quote e ctx value),
                  Session.instantiate_pi e type_ value ))
              (term, type_)
              [ la; lt; base; face; family; equiv ]
        | ( Core.Def id,
            [ { Operators.arg_visibility = Core.Explicit; _ } ],
            Core.VDef
              (sub, [ _; Core.EApp face; Core.EApp carrier; Core.EApp level ]) )
          when let carrier = Core.force_operand e.Session.core carrier in
               Options.cubical e.options <> `None
               && Session.builtin e "SUBIN" = Some id
               && Session.builtin e "SUB" = Some sub
               && Option.is_some (Session.path_type e carrier) ->
            let face = Core.force_operand e.Session.core face in
            let carrier = Core.force_operand e.Session.core carrier in
            let level = Core.force_operand e.Session.core level in
            List.fold_left
              (fun (term, type_) value ->
                ( Core.App (term, Session.quote e ctx value),
                  Session.instantiate_pi e type_ value ))
              (term, type_) [ level; carrier; face ]
        | _ -> (term, type_)
      in
      let #(term, type_, arguments, prepared) =
        prepare_equivalence e ctx term type_ arguments
      in
      let arguments =
        match prepared with
        | None -> arguments
        | Some _ -> with_composition e ctx term arguments
      in
      let term =
        Heads.check_application ~check:check_argument ~apply:apply_arguments e
          ctx token term type_ arguments expected
      in
      check_kan_application e ctx token term;
      term
  | Heads.Head_projections candidates ->
      let term, type_, arguments =
        projection_head e ctx token candidates arguments (Some expected)
      in
      Heads.check_application ~check:check_argument ~apply:apply_arguments e ctx
        token term type_ arguments expected
  | Heads.Head_sort universe ->
      let term, type_ =
        Heads.sort_application ~check:check_tree e ctx token universe arguments
      in
      Sizes.subtype e ctx token type_ expected;
      term
  | Heads.Head_synonym (synonym, reference) ->
      Synonym_terms.check_synonym ~apply:apply_arguments ~check:check_argument
        ~path_boundary e ctx tree ~reference synonym arguments expected

and record_expression e ctx (expr : Parse.expr) fields modules expected =
  match expected with
  | Core.VFlex _ -> (
      match Heads.records_with_fields e fields with
      | _ :: _ :: _ -> postpone_record e ctx expr expected
      | candidates ->
          let inferred = record_candidate e ctx expr candidates in
          let term = construct_record e ctx expr fields modules inferred in
          Sizes.subtype e ctx expr.first inferred expected;
          term)
  | _ -> construct_record e ctx expr fields modules expected

and infer_record_expression e ctx (expr : Parse.expr) fields modules =
  match Heads.records_with_fields e fields with
  | _ :: _ :: _ ->
      let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
      (postpone_record e ctx expr type_, type_)
  | candidates ->
      let type_ = record_candidate e ctx expr candidates in
      (construct_record e ctx expr fields modules type_, type_)

and record_candidate e ctx (expr : Parse.expr) = function
  | [ found ] -> Heads.infer_record_type e ctx expr.first found
  | _ -> Session.fail e expr.first "no record in scope has the written fields"

and postpone_record e ctx (expr : Parse.expr) expected =
  Core.set_origin e.Session.core expr.first;
  let constructor_meta = Core.meta_count e.core in
  let term = Metas.typed_meta e ctx expr.first expected in
  e.constructor_obligations <-
    {
      Session.constructor_ctx = ctx;
      Session.constructor_meta;
      Session.constructor_placeholder = Session.eval e ctx term;
      Session.constructor_type = expected;
      Session.constructor_token = expr.first;
      Session.constructor_candidates = [];
      Session.constructor_operands =
        Session.Postponed_record
          {
            Session.record = expr;
            Session.record_scope = e.scope;
            Session.record_fixities = e.fixities;
            Session.record_notations = e.field_notations;
            Session.record_erasing = e.erasing;
          };
    }
    :: e.constructor_obligations;
  term

and check_record_update e ctx (expr : Parse.expr) original fields expected =
  match expected with
  | Core.VFlex _ | Core.VBlocked _ ->
      let term, inferred = infer_record_update e ctx expr original fields in
      Sizes.subtype e ctx expr.first inferred expected;
      term
  | _ ->
      let original = check e ctx original expected in
      update_record e ctx expr fields original expected

and infer_record_update e ctx expr original fields =
  let term, type_ = infer e ctx original in
  let term, type_ = Heads.insert_implicit e ctx term type_ in
  (update_record e ctx expr fields term type_, type_)

and update_record e ctx (expr : Parse.expr) fields original type_ =
  let construct ctx slot =
    let inherit_field projection expected =
      let head ctx =
        let record = Core.Var (ctx.Context.level - 1 - slot) in
        let term, type_ =
          Heads.postfix_projection e ctx expr.first record type_ projection
        in
        Heads.Head_term (term, type_)
      in
      check_record_operand e ctx expr.first head expected
    in
    Heads.check_record ~inherit_field ~check ~check_member:check_record_member e
      ctx expr fields [] type_
  in
  match original with
  | Core.Var index -> construct ctx (ctx.Context.level - 1 - index)
  | _ ->
      (* Bind the original once and make the let visible to term checking
         and termination through a typed auxiliary. *)
      let inner =
        Session.define e ctx "" (Core.explicit "") type_
          (Session.eval e ctx original)
      in
      let body = construct inner ctx.level in
      e.Session.auxiliaries <- e.auxiliaries + 1;
      let name = Printf.sprintf "update-%d" e.auxiliaries in
      let id = Session.add_function e ctx name (Session.quote e ctx type_) in
      let rec bind_prefix count tree =
        if count = 0 then tree else bind_prefix (count - 1) (Core.Bind tree)
      in
      Session.install e id
        (bind_prefix ctx.level (Core.Bound (original, Core.Body body)));
      e.group <- (id, expr.first) :: e.group;
      (match e.generalizing with
      | Some generalizing -> Session.capture_reference generalizing id
      | None -> ());
      fst (Heads.global_reference e ctx id ctx.level)

and construct_record e ctx expr fields modules type_ =
  let modules = List.map (record_module e ctx) modules in
  Heads.check_record ~check ~check_member:check_record_member e ctx expr fields
    modules type_

and record_module e ctx (entry : Parse.module_assignment) =
  let name = entry.module_name in
  let token = name.first in
  match Session.opened_module e name with
  | Some contents ->
      let filtered = Imports.apply_directive e token contents entry.directive in
      (* The target fields can constrain both the module arguments and local
         definitions in them, including the clauses of a copattern lambda.
         The enclosing declaration checks any obligations left over. *)
      let defer = e.Session.defer_local_types in
      e.defer_local_types <- true;
      let fields =
        Fun.protect
          ~finally:(fun () -> e.defer_local_types <- defer)
          (fun () ->
            Applied_modules.apply ~apply_arguments e ctx token contents filtered
              entry.arguments)
      in
      (token, fields)
  | None ->
      Session.fail e token
        ("no module " ^ Parse.name_text e.tokens name ^ " in scope")

and check_record_member e ctx token member expected =
  check_record_operand e ctx token
    (fun ctx -> Heads.head_of_entity e ctx token member)
    expected

and check_record_operand e ctx token head expected =
  match Core.force e.Session.core expected with
  | Core.VPi (binder, domain, closure)
    when binder.Core.visibility <> Core.Explicit ->
      let inner = Session.bind e ctx "" binder domain in
      let result =
        Core.instantiate e.core closure (Core.VRigid (ctx.Context.level, []))
      in
      Core.Lam (binder, check_record_operand e inner token head result)
  | expected ->
      let origin =
        Mixfix.Leaf { Parse.first = token; last = token; form = Ident }
      in
      check_application_head e ctx origin token (head ctx) [] expected

(* Check a postponed lambda once its domain is known, or, with [force],
   as it stands. *)
let rec resolve_lambda ~force e obligation =
  match obligation.Session.constructor_operands with
  | Session.Postponed_lambda
      {
        lambda;
        lambda_scope;
        lambda_fixities;
        lambda_notations;
        lambda_erasing;
        lambda_compile_time;
      } -> (
      let ctx = obligation.constructor_ctx in
      let clauses =
        match lambda.form with
        | Parse.Ext_lambda (_, clauses) -> clauses
        | _ -> []
      in
      let scope, fixities, notations, erasing, compile_time =
        ( e.Session.scope,
          e.fixities,
          e.field_notations,
          e.erasing,
          e.compile_time )
      in
      e.scope <- lambda_scope;
      e.fixities <- lambda_fixities;
      e.field_notations <- lambda_notations;
      e.erasing <- lambda_erasing;
      e.compile_time <- lambda_compile_time;
      let system = leading_variable e clauses <> None in
      let needs_carrier =
        match lambda.form with
        (* A typed binder rules out a path lambda. Once the other
           operands have had their turn, use its annotation to infer
           the function type before splitting a path clause. *)
        | Parse.Lambda
            ( { visibility = Explicit; type_ = Some _; pattern = None; _ } :: _,
              _ ) ->
            false
        | Parse.Lambda _ -> true
        | _ -> false
      in
      let restore () =
        e.scope <- scope;
        e.fixities <- fixities;
        e.field_notations <- notations;
        e.erasing <- erasing;
        e.compile_time <- compile_time
      in
      if
        (not force)
        && ((match lambda.form with
            | Parse.Absurd_lambda visibility ->
                waits_for_empty_domain e ctx
                  (Operators.visibility_of visibility)
                  obligation.constructor_type
            | Parse.Lambda _
              when waits_for_instance e obligation.constructor_type ->
                true
            | Parse.Lambda ({ pattern = Some _; _ } :: _, _) ->
                waits_for_telescope e ctx obligation.constructor_type
                || Options.cubical e.options <> `None
                   && waits_for_lambda_domain e ctx lambda
                        obligation.constructor_type
            | Parse.Lambda _ when Options.cubical e.options <> `None ->
                waits_for_lambda_domain e ctx lambda obligation.constructor_type
            | _ -> waits_for_domain e ctx clauses obligation.constructor_type)
           || (system || needs_carrier)
              &&
              match Core.force e.core obligation.constructor_type with
              | Core.VFlex _ -> true
              | _ -> false)
      then (
        restore ();
        false)
      else
        let term =
          (* It belongs to the declaration being finished, which settles
             what the lambda leaves, including the equations it waited on. *)
          e.nesting <- e.nesting + 1;
          Fun.protect
            ~finally:(fun () ->
              e.nesting <- e.nesting - 1;
              restore ())
            (fun () ->
              if system then
                check_variable_then_system e ctx lambda clauses
                  obligation.constructor_type
              else
                match lambda.form with
                | Parse.Lambda (bindings, body) ->
                    check_lambda e ctx lambda.first
                      (Operators.lambda_names e bindings)
                      body obligation.constructor_type
                | _ ->
                    e.hooks.extended_lambda e ctx lambda
                      obligation.constructor_type)
        in
        Core.set_origin e.core obligation.constructor_token;
        match
          Core.equate e.core ctx.Context.level
            obligation.constructor_placeholder (Session.eval e ctx term)
        with
        | () -> true
        | exception Core.Mismatch ->
            Session.fail e obligation.constructor_token
              "lambda conflicts with the expected result")
  | _ -> false

and resolve_constructor e obligation =
  match obligation.Session.constructor_operands with
  | Session.Postponed_lambda _ -> resolve_lambda ~force:false e obligation
  | Session.Postponed_record record -> resolve_record e obligation record
  | Session.Postponed_projection
      {
        projection_receiver;
        projection_receiver_type;
        projection_candidates;
        projection_last;
        projection_erasing;
        projection_compile_time;
      } -> (
      Core.tick e.Session.core;
      match Heads.force_indexed_type e projection_receiver_type with
      | Core.VFlex _ | Core.VBlocked _ -> false
      | type_ ->
          let ctx = obligation.constructor_ctx in
          let token = obligation.constructor_token in
          let erasing, compile_time = (e.erasing, e.compile_time) in
          e.erasing <- projection_erasing;
          e.compile_time <- projection_compile_time;
          Fun.protect
            ~finally:(fun () ->
              e.erasing <- erasing;
              e.compile_time <- compile_time)
            (fun () ->
              let field =
                { Parse.first = token; last = projection_last; form = Ident }
              in
              let term, type_ =
                select_postfix_projection e ctx field projection_candidates
                  projection_receiver type_
              in
              Session.unify e ctx token type_ obligation.constructor_type;
              Core.set_origin e.core token;
              match
                Core.equate e.core ctx.Context.level
                  obligation.constructor_placeholder (Session.eval e ctx term)
              with
              | () -> true
              | exception Core.Mismatch ->
                  Session.fail e token
                    "projection conflicts with the expected result"))
  | Session.Bare_constructor _ | Session.Written_constructor _ ->
      resolve_written_constructor e obligation

(* Check a postponed record expression once its type is a record. *)
and resolve_record e obligation
    ({
       Session.record;
       Session.record_scope;
       Session.record_fixities;
       Session.record_notations;
       Session.record_erasing;
     } :
      Session.postponed_record) =
  let ctx = obligation.Session.constructor_ctx in
  match Core.force e.Session.core obligation.constructor_type with
  | Core.VFlex _ | Core.VBlocked _ -> false
  | expected -> (
      let fields, modules =
        match record.form with
        | Parse.Record_expr fields -> (fields, [])
        | Parse.Record_from_modules (fields, modules) -> (fields, modules)
        | _ -> raise (Core.Internal "postponed record")
      in
      let scope, fixities, notations, erasing =
        (e.scope, e.fixities, e.field_notations, e.erasing)
      in
      e.scope <- record_scope;
      e.fixities <- record_fixities;
      e.field_notations <- record_notations;
      e.erasing <- record_erasing;
      let term =
        Fun.protect
          ~finally:(fun () ->
            e.scope <- scope;
            e.fixities <- fixities;
            e.field_notations <- notations;
            e.erasing <- erasing)
          (fun () -> construct_record e ctx record fields modules expected)
      in
      Core.set_origin e.core obligation.constructor_token;
      match
        Core.equate e.core ctx.Context.level obligation.constructor_placeholder
          (Session.eval e ctx term)
      with
      | () -> true
      | exception Core.Mismatch -> raise (Core.Internal "postponed record"))

and resolve_written_constructor e obligation =
  let ctx = obligation.Session.constructor_ctx in
  let token = obligation.constructor_token in
  match
    Heads.constructor_result_head e ctx.Context.level
      obligation.constructor_type
  with
  | None -> false
  | Some _ -> (
      let check use arguments =
        Heads.check_constructor ~apply:apply_arguments ~check:check_argument e
          ctx token ~use obligation.constructor_candidates arguments
          obligation.constructor_type
      in
      let term =
        match obligation.constructor_operands with
        | Session.Postponed_lambda _ | Session.Postponed_record _
        | Session.Postponed_projection _ ->
            raise (Core.Internal "postponed lambda or record")
        | Session.Bare_constructor use -> check use []
        | Session.Written_constructor
            {
              head;
              operands;
              operand_scope;
              operand_fixities;
              operand_notations;
              operand_erasing;
              operand_compile_time;
              operand_instances;
            } ->
            let arguments =
              List.map
                (fun operand ->
                  {
                    Operators.arg_visibility =
                      operand.Session.constructor_visibility;
                    Operators.arg_name = operand.constructor_name;
                    Operators.arg_tree = operand.constructor_tree;
                    Operators.arg_binders = operand.constructor_binders;
                    Operators.arg_checker = None;
                  })
                operands
            in
            let scope, fixities, notations, erasing, compile_time, instances =
              ( e.Session.scope,
                e.fixities,
                e.field_notations,
                e.erasing,
                e.compile_time,
                e.scoped_instances )
            in
            e.scoped_instances <- operand_instances;
            e.scope <- operand_scope;
            e.fixities <- operand_fixities;
            e.field_notations <- operand_notations;
            e.erasing <- operand_erasing;
            e.compile_time <- operand_compile_time;
            Fun.protect
              (fun () ->
                match head with
                | Session.Direct_constructor use -> check use arguments
                | Session.Synonym_constructor (reference, synonym, tree) ->
                    Synonym_terms.check_synonym ~apply:apply_arguments
                      ~check:check_argument ~path_boundary e ctx tree ~reference
                      synonym arguments obligation.constructor_type)
              ~finally:(fun () ->
                e.scope <- scope;
                e.fixities <- fixities;
                e.field_notations <- notations;
                e.erasing <- erasing;
                e.compile_time <- compile_time;
                e.scoped_instances <- instances)
      in
      Core.set_origin e.core token;
      let core = e.core and placeholder = obligation.constructor_placeholder in
      (* Repeated uses of a lifted let can unfold to an exponentially larger
         constructor tree during solution readback. Preserve checked calls
         for this assignment, with no marks authorizing argument inference.
         A failed or postponed trial restores the ordinary comparison. *)
      let retain_let_calls () =
        let marks = Interface.inference_marks e.session.view in
        let remaining = ref 64 in
        let rec uses_let = function
          | Core.Def id -> Session.Ids.mem e.session.let_values id
          | Core.App (head, argument) when !remaining > 0 ->
              decr remaining;
              uses_let argument || uses_let head
          | _ -> false
        in
        core.call_inference = Core.Unique
        && Core.Inference_ids.is_empty marks
        && core.operand_capture = None
        && core.faces.path < 0
        && (not (Core.rewriting_active core))
        && (not (Core.meta_solved core obligation.constructor_meta))
        && Session.Ids.length e.session.let_values > 0
        && uses_let term
        &&
        (core.call_inference <- Core.Marked marks;
         Fun.protect
           ~finally:(fun () -> core.call_inference <- Core.Unique)
           (fun () ->
             Core.try_equate core ctx.level placeholder
               (Session.eval e ctx term)))
      in
      match
        if not (retain_let_calls ()) then
          Core.equate core ctx.level placeholder (Session.eval e ctx term)
      with
      | () -> true
      | exception Core.Mismatch ->
          Session.fail e token "constructor conflicts with the expected result")

let force_lambda e obligation = ignore (resolve_lambda ~force:true e obligation)
