open Core
open Context
open Session
open Operators
open Metas
open Heads
open Synonym_terms

(* A binary relation applied to two distinct hidden variables is a pattern.
   Keep those variables rigid when checking a named operand against it.
   Ordinary implicit insertion still handles unary families, which can
   specialize the operand at an index determined by a later argument. *)
let relation_on_hidden_variables e ctx expected =
  let rec inspect level type_ =
    match Core.force e.core type_ with
    | VPi (binder, _, closure) when binder.visibility = Implicit ->
        inspect (level + 1)
          (Core.instantiate e.core closure (VRigid (level, [])))
    | VPi (binder, domain, _) when binder.visibility = Explicit -> (
        match Core.force e.core domain with
        | VFlex (_, EApp (VRigid (right, [])) :: EApp (VRigid (left, [])) :: _)
          ->
            left >= ctx.level && right >= ctx.level && left <> right
        | _ -> false)
    | _ -> false
  in
  inspect ctx.level expected

(* A polymorphic proof may take a level and a carrier before the
   relation's indices. Insert only the surplus parameters so that the
   indices are still rigid when we compare the two relations. *)
let specialize_relation e ctx token term type_ expected =
  let rec open_hidden level type_ =
    match Core.force e.core type_ with
    | VPi ({ visibility = Implicit; _ }, _, body) ->
        Core.tick e.core;
        open_hidden (level + 1)
          (Core.instantiate e.core body (VRigid (level, [])))
    | result -> #(level, result)
  in
  (* [fold sym convert] needs the relation supplied by [convert].
     Only specialize a proof with successive premises [R x y] and
     [R y z] on three distinct hidden indices. *)
  let #(level, premises) = open_hidden ctx.level expected in
  let follows relation x y body =
    match
      Core.force e.core (Core.instantiate e.core body (VRigid (level, [])))
    with
    | VPi ({ visibility = Explicit; _ }, second, _) -> (
        match Core.force e.core second with
        | VFlex (other, EApp (VRigid (z, [])) :: EApp (VRigid (middle, [])) :: _)
          ->
            relation = other && y = middle && z >= ctx.level && z < level
            && z <> x && z <> y
        | _ -> false)
    | _ -> false
  in
  let extra =
    match premises with
    | VPi ({ visibility = Explicit; _ }, first, body) -> (
        match Core.force e.core first with
        | VFlex (relation, EApp (VRigid (y, [])) :: EApp (VRigid (x, [])) :: _)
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
        | VPi
            ( {
                visibility = Implicit;
                irrelevant = false;
                erased = false;
                tactic = None;
                _;
              },
              domain,
              body ) ->
            let arg = fresh_argument e ctx in
            let value = eval e ctx arg in
            arguments := (arg, value, domain) :: !arguments;
            insert (n - 1) (Core.instantiate e.core body value)
        | _ -> raise Mismatch
    in
    (* Only core assignments are trailed. Register the ordinary type and
       quantity obligations after the comparison commits. *)
    match
      Core.trial ~commit:true e.core (fun () ->
          Core.set_origin e.core token;
          insert extra type_)
    with
    | Different | Waits -> None
    | Fits ->
        let apply term (arg, value, domain) =
          expect_meta_type e ctx token value domain;
          App (term, arg)
        in
        Some (List.fold_left apply term (List.rev !arguments))

let do_match_name e ctx token name =
  name <> "_"
  && lookup ctx name < 0
  &&
  match Scope.find e.scope name with
  | Some entry -> (
      match pattern_entity e token (Some entry.entity) with
      | Some (Constructors _ | Synonym _) -> true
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
    if !used && lookup ctx name < 0 && Scope.find e.scope name = None then
      fail e origin.first ("not in scope for do notation: " ^ name)
  in
  require bind "_>>=_";
  require sequence "_>>_";
  List.map
    (function
      | Parse.Do_bind { name; arrow; value }
        when do_match_name e ctx name (binder_spelling e name) ->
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
  match Generated.find_opt key e.generated with
  | Some (Generated_term check) -> check ctx expected
  | Some (Generated_pattern _) | None ->
      raise (Internal "a generated term outside its declaration")

(* The domain of an absurd lambda can have a known head but open indices.
   A later argument of an enclosing application may determine emptiness. *)
let waits_for_empty_domain e ctx visibility expected =
  let rec inspect level type_ =
    match Core.force e.core type_ with
    | VFlex _ -> true
    | VPi (binder, domain, _) when binder.visibility = visibility ->
        term_has_meta e (Core.quote e.core level domain)
    | VPi (binder, _, closure) when binder.visibility <> Explicit ->
        Core.tick e.core;
        inspect (level + 1)
          (Core.instantiate e.core closure (VRigid (level, [])))
    | _ -> false
  in
  inspect ctx.level expected

(* In a local family such as [λ i → P (p i)], a later use of p
   can still decide whether it is a path or a function. Wait only
   for a direct application of a local to this interval binder. *)
let rec pending_interval_argument e ctx name (arg : Parse.expr) =
  match arg.form with
  | Parse.Paren inner ->
      Core.tick e.core;
      pending_interval_argument e ctx name inner
  | Parse.Raw_app
      [
        ({ form = Parse.Ident; _ } as fn); ({ form = Parse.Ident; _ } as point);
      ]
    when fn.first = fn.last && point.first = point.last
         && String.equal (text e point.first) name -> (
      let spelling = text e fn.first in
      let index = lookup ctx spelling in
      index >= 0
      && (not (String.equal spelling name))
      &&
      match Core.force e.core (List.nth ctx.types index) with
      | VFlex _ -> true
      | _ -> false)
  | _ -> false

(* A lambda's parameter can contribute instance fields even when
   unnamed. Let its domain settle before an overloaded numeral
   decides whether the next argument can be applied. *)
let uses_numeral e (body : Parse.expr) =
  let rec search i =
    Core.tick e.core;
    i <= body.last
    &&
    match Lex.kind e.tokens i with
    | Lex.Decimal | Lex.Natural -> true
    | _ -> search (i + 1)
  in
  literal_converter e Interface.From_nat >= 0 && search body.first

(* A later use can decide whether [h] is a square or a function.
   Look for [h i j] or [h j i] at the head of the body, or as a
   parenthesised operand. In [g h i j] the arguments belong to g. *)
let pending_square e ctx i j args =
  let i = text e i and j = text e j in
  let candidate (fn : Parse.expr) (x : Parse.expr) (y : Parse.expr) =
    match (fn.form, x.form, y.form) with
    | Parse.Ident, Parse.Ident, Parse.Ident
      when fn.first = fn.last && x.first = x.last && y.first = y.last -> (
        let a = text e x.first and b = text e y.first in
        ((String.equal a i && String.equal b j)
        || (String.equal a j && String.equal b i))
        &&
        let name = text e fn.first in
        (not (String.equal name i || String.equal name j))
        &&
        let index = lookup ctx name in
        index >= 0
        &&
        match Core.force e.core (List.nth ctx.types index) with
        | VFlex _ -> true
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

(* In a family [λ p → PathP (λ i → P (p i)) x y], the type of p
   determines whether [p i] computes at the endpoints. A later path
   argument can supply it. Do not delay ordinary record families whose
   result is needed to split the following arguments. *)
let waits_for_lambda_domain e ctx (expr : Parse.expr) expected =
  match expr.form with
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
      match Core.force e.core expected with
      | VPi ({ visibility = Explicit; _ }, domain, _) -> (
          match Core.force e.core domain with
          | VDef (id, []) -> builtin e "INTERVAL" = Some id
          | _ -> false)
      | t -> Option.is_some (path_type e t))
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
         | VPi ({ visibility = Explicit; _ }, domain, _) -> (
             match Core.force e.core domain with VFlex _ -> true | _ -> false)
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
      | VPi ({ visibility = Explicit; _ }, domain, { body = Sort _; _ }) -> (
          match Core.force e.core domain with
          | VFlex _ -> (
              let spelling = text e head.first in
              lookup ctx spelling < 0
              && (not (String.equal spelling (text e name)))
              &&
              match find_entity e head with
              | Some (Global { id; _ }) -> builtin e "PATHP" = Some id
              | _ -> false)
          | VDef (id, [])
            when e.defer_local_types && builtin e "INTERVAL" = Some id ->
              List.exists (pending_interval_argument e ctx (text e name)) args
          | _ -> false)
      | type_ when Option.is_some (path_type e type_) ->
          let pending = pending_interval_argument e ctx (text e name) in
          pending body || List.exists pending args
      | _ -> false)
  | _ -> false

(* The template belongs to a checked telescope. Limit substitution to a
   small expression whose free variables all have entries. In particular
   do not copy a metaprogram or an unresolved signature into the client. *)
let carrier_template e arity body =
  let rec count depth left = function
    | _ when left <= 0 -> 0
    | Var i when i >= 0 && i < depth -> left - 1
    | Def _ -> left - 1
    | Meta i when Option.is_some e.core.metas.(i).solution -> left - 1
    | App (f, x) -> count depth (count depth (left - 1) f) x
    | Lam
        ( {
            tactic = None;
            transport_levels = Unknown_levels | Closed_levels _;
            _;
          },
          b ) ->
        count (depth + 1) (left - 1) b
    | Lam ({ tactic = None; transport_levels = Open_levels (d, c); _ }, b) ->
        let left = count depth (left - 1) d in
        let left = count depth left c in
        count (depth + 1) left b
    | Sort (Universe l) -> count depth (left - 1) l
    | _ -> 0
  in
  match body with
  | App (App (App (App (Def eq, _), _), _), _) ->
      builtin e "EQUIV" = Some eq && count arity 129 body > 0
  | _ -> false

(* Two visible operands after any leading ordinary hidden parameters.
   Start from the actual closure so its syntax and environment agree. *)
let equivalence_result e type_ =
  let rec result arity count (binder : binder) body =
    if arity > 16 || binder.irrelevant || binder.erased || binder.tactic <> None
    then false
    else
      match (binder.visibility, count, body) with
      | Explicit, 1, body -> carrier_template e arity body
      | Explicit, 0, Pi (b, _, body) -> result (arity + 1) 1 b body
      | Implicit, 0, Pi (b, _, body) -> result (arity + 1) 0 b body
      | _ -> false
  in
  match type_ with
  | VPi (b, _, { env = []; body }) -> result 1 0 b body
  | _ -> false

(* The closure of a local function type can come from a shorter
   telescope. Reuse a slot only if it is still the very same rigid
   variable. Refined, let-bound and inaccessible variables need the
   ordinary check. *)
let rigid_substitution ctx env =
  (* The captured slots of an unrefined telescope are in descending level
     order. Traverse all three context lists in lockstep, skipping newer
     binders once. A reordered environment takes the ordinary path. *)
  let rec collect level values binders bound acc = function
    | [] -> Some (List.rev acc)
    | VRigid (slot, []) :: rest as pending when slot >= 0 && slot <= level -> (
        match (values, binders, bound) with
        | _ :: vs, _ :: bs, _ :: flags when slot < level ->
            collect (level - 1) vs bs flags acc pending
        | VRigid (i, []) :: vs, (binder : binder) :: bs, true :: flags
          when i = slot && not (binder.irrelevant || binder.erased) ->
            collect (level - 1) vs bs flags
              (var (ctx.level - 1 - slot) :: acc)
              rest
        | _ -> None)
    | _ -> None
  in
  collect (ctx.level - 1) ctx.env ctx.binders ctx.bound [] env

(* Read the domains before substituting the next checked parameter. *)
let parameter_domains e family arguments =
  let rec collect ty acc = function
    | [] -> Some (List.rev acc)
    | (syntax, value) :: rest -> (
        match Core.force e.core ty with
        | VPi ({ irrelevant = false; erased = false; _ }, known, next) ->
            collect
              (Core.instantiate e.core next value)
              ((syntax, value, known) :: acc)
              rest
        | _ -> None)
  in
  collect (Core.global e.core family).type_value [] arguments

let rec apply_parameters e ctx term ty = function
  | [] -> Some (term, ty)
  | (syntax, value, known) :: rest -> (
      match Core.force e.core ty with
      | VPi
          ( {
              visibility = Implicit;
              irrelevant = false;
              erased = false;
              tactic = None;
              _;
            },
            wanted,
            next )
        when Core.convertible e.core ctx.level known wanted ->
          apply_parameters e ctx
            (App (term, syntax))
            (Core.instantiate e.core next value)
            rest
      | _ -> None)

let ordinary_hidden (b : binder) =
  b.visibility = Implicit && (not (b.irrelevant || b.erased)) && b.tactic = None

let ordinary_visible (b : binder) =
  b.visibility = Explicit && (not (b.irrelevant || b.erased)) && b.tactic = None

(* Sections can abstract the two carriers in level, type, level, type
   order. Test the equivalence domain with four fresh variables. *)
let inverse_section e ctx ty =
  match ty with
  | VPi
      ( f,
        _,
        {
          env = [];
          body =
            Pi
              ( a,
                Sort (Universe (Var 0)),
                Pi
                  ( g,
                    _,
                    Pi
                      ( b,
                        Sort (Universe (Var 0)),
                        Pi (w, _, Pi (y, Var 1, Var 4)) ) ) );
        } )
    when ordinary_hidden f && ordinary_hidden a && ordinary_hidden g
         && ordinary_hidden b && ordinary_visible w && ordinary_visible y -> (
      match builtin e "EQUIV" with
      | None -> false
      | Some eq ->
          let v i = VRigid (ctx.level + i, []) in
          let rec open_at t i =
            match Core.force e.core t with
            | VPi (_, domain, next) ->
                if i = 4 then
                  let expected =
                    Core.eval e.core
                      [ v 3; v 2; v 1; v 0 ]
                      (App (App (App (App (Def eq, Var 3), Var 1), Var 2), Var 0))
                  in
                  Core.convertible e.core (ctx.level + 4) domain expected
                else open_at (Core.instantiate e.core next (v i)) (i + 1)
            | _ -> false
          in
          open_at ty 0)
  | _ -> false

let supply_carriers e ctx term type_ raw env eq inverse params =
  let known p =
    ( Quotation.substitute ~lambda_annotations:true e.core raw p,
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
      if k < 0 then match t with Def h -> h = relation | _ -> false
      else
        match t with
        | App (fn, Var index) ->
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
    | Pi (binder, _, body) when n < count && ordinary_hidden binder ->
        check (n + 1) body
    | Pi (p, left, Pi (q, right, result))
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
  | App (App (App (App (Def f, _), _), (App (App (_, _), _) as a)), _)
    when builtin e "EQUIVFUN" = Some f -> (
      match Core.spine_view [] a with
      | ( Def relation,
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
    | (_, level, VDef (id, [])) :: rest when id = Core.level_type -> (
        match prefix with
        | App (fn, argument) ->
            let actual =
              Core.eval e.core (VRigid (ctx.level, []) :: env) argument
            in
            Core.convertible e.core (ctx.level + 1) actual level
            && check fn rest
        | _ -> false)
    | _ -> false
  in
  check prefix (List.rev levels)

let apply_objects e ctx term type_ relation width args (middle, env, prefix) =
  let params = List.map (fun t -> (t, eval e ctx t)) args in
  match parameter_domains e relation params with
  | None -> None
  | Some ps -> (
      let left = take width ps in
      let right = take width (drop width ps) in
      match drop (width * 2) ps with
      | [ x; z ] when same_middle_levels e ctx env prefix left ->
          apply_parameters e ctx term type_
            (left @ left @ right @ [ x; middle; z ])
      | _ -> None)

(* The second projection has declared type R (f y) x. Require the
   very same checked x in the captured slot. The pair binder itself
   cannot witness x. Do not invert a reduced application of R. *)
let proof_middle e relation width ty ((_, value, _) as middle) =
  let rec prefix n = function
    | Def id -> n = 0 && id = relation
    | App (fn, _) when n > 0 -> prefix (n - 1) fn
    | _ -> false
  in
  match Core.force e.core ty with
  | VDef (sigma, EApp (VLam (_, { body = App (App (rel, _), Var i); env })) :: _)
    when builtin e "SIGMA" = Some sigma
         && i > 0 && i <= 32
         && prefix (2 * width) rel -> (
      match List.nth_opt env (i - 1) with
      | Some x when x == value -> Some (middle, env, rel)
      | _ -> None)
  | _ -> None

let explicit_operand a =
  a.arg_visibility = Explicit
  && a.arg_name = None && a.arg_checker = None && a.arg_binders = []

(* Only direct references to a closed signature. Leave notation,
   aliases, macros and local shadowing to ordinary elaboration. *)
let global_application e ctx expr =
  match tree_of e ctx expr with
  | Mixfix.Apply
      ( Mixfix.Leaf ({ form = Parse.Ident; first; last } as atom),
        (([ _; _ ] | [ _; _; _ ]) as args) )
    when first = last
         && lookup ctx (text e first) < 0
         && Option.is_none (macro_entity e ctx atom) -> (
      match find_entity e atom with
      | Some (Global { id; prefix = 0; _ }) ->
          let args = List.map (argument_of e) args in
          if List.for_all explicit_operand args then Some (atom, id, args)
          else None
      | _ -> None)
  | _ -> None

(* [(c x) i] may apply an overloaded path constructor. Keep the
   application together so its expected datatype can select the
   constructor before checking the interval. Only regroup a resolved
   prefix application, preserving the grouping of every operand. *)
let grouped_constructor e ctx (tree : Parse.expr Mixfix.tree) expected =
  let rec prefix (expr : Parse.expr) =
    match expr.form with
    | Parse.Paren inner ->
        Core.tick e.core;
        prefix inner
    | Parse.Raw_app (({ form = Parse.Ident; first; last } as head) :: _)
      when first = last && lookup ctx (text e first) < 0 -> (
        match find_entity e head with
        | Some (Constructors (_ :: _ :: _)) -> (
            match tree_of e ctx expr with
            | Mixfix.Apply (Mixfix.Leaf atom, _) as prefix when atom == head ->
                Some prefix
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  match tree with
  | Mixfix.Apply
      ( Mixfix.Leaf { Parse.form = Parse.Paren inner; _ },
        ([ Mixfix.Leaf { form = Parse.Ident | Parse.Paren _; _ } ] as args) )
    when Options.cubical e.options <> `None
         &&
         match expected with
         | VDef (id, _) -> Option.is_some (datatype_of e id)
         | _ -> false -> (
      match prefix inner with
      | Some head -> Mixfix.Apply (head, args)
      | None -> tree)
  | _ -> tree

(* An instance may compute the very first binder of a lambda. Inside
   another lambda its search can wait for the outer domain to settle,
   since that domain might expose instance fields. Keep the goal live
   until checking the enclosing result has constrained those fields. *)
let waits_for_instance e expected =
  e.instance_obligations <> []
  &&
  match Core.force e.core expected with
  | VBlocked (_, _, blocker) when blocker >= 0 ->
      Instances.try_blocker e blocker = `Waiting
  | _ -> false

let rec check e ctx (expr : Parse.expr) expected =
  Core.tick e.core;
  Core.set_origin e.core expr.first;
  match expr.form with
  | Parse.Paren inner -> check e ctx inner expected
  | Parse.Idiom alternatives ->
      check_tree e ctx (idiom e ctx expr alternatives) expected
  | Parse.Do (statements, result) ->
      let statements = do_statements e ctx expr statements result in
      check_do e ctx expr statements result expected
  | Parse.Do_continuation (statements, result) ->
      check_do e ctx expr statements result expected
  | Parse.Lambda _
    when Options.cubical e.options <> `None
         &&
         match Core.force e.core expected with
         | VFlex _ -> true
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
      check_lambda e ctx expr.first (lambda_names e bindings) body expected
  | Parse.Ext_lambda (Some _, _) when e.compile_time = 0 ->
      fail e expr.first
        "[LambdaIsErased] Erased pattern-matching lambdas may only be used in \
         erased contexts"
  | Parse.Ext_lambda (_, clauses) when List.for_all face_clause clauses ->
      check_system e ctx expr.first clauses expected
  | Parse.Ext_lambda (_, clauses) when leading_variable e clauses <> None -> (
      match Core.force e.core expected with
      | VFlex _ -> postpone_lambda e ctx expr expected
      | _ -> check_variable_then_system e ctx expr clauses expected)
  | Parse.Ext_lambda (_, clauses) when waits_for_domain e ctx clauses expected
    ->
      postpone_lambda e ctx expr expected
  | Parse.Absurd_lambda visibility
    when waits_for_empty_domain e ctx (visibility_of visibility) expected ->
      postpone_lambda e ctx expr expected
  | Parse.Absurd_lambda _ | Parse.Ext_lambda _ ->
      (* Compile written hidden patterns before inserting any omitted ones. *)
      e.hooks.extended_lambda e ctx expr expected
  | Parse.Question -> (
      (* A goal is never success by itself. A solver may propose a term; it
         is accepted only after the kernel checker confirms its type. *)
      match e.hooks.solve with
      | None -> fail e expr.first "unsolved goal"
      | Some solve -> (
          match
            solve
              { goal_core = e.core; goal_ctx = ctx; goal_type = expected }
              expr
          with
          | Some term when Kernel.verify e ctx term expected -> term
          | _ -> fail e expr.first "unsolved goal"))
  | Parse.Let (declarations, body) -> (
      match Core.force e.core expected with
      | VPi (binder, domain, closure)
        when binder.visibility <> Explicit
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
          let inner = bind e ctx "" binder domain in
          Lam
            ( binder,
              check e inner expr
                (Core.instantiate e.core closure (VRigid (ctx.level, []))) )
      | _ ->
          fst
            (e.hooks.local_block_term e ctx declarations (fun ctx ->
                 (check e ctx body expected, expected))))
  | Parse.Generated key -> generated e key ctx expected
  | Parse.Underscore when e.erasing <> 0 ->
      (* Keep the whole evidence goal visible to conversion. An inserted
         hidden lambda would conceal its metavariable under the erased head. *)
      let meta = Core.meta_count e.core in
      let term = typed_meta e ctx expr.first expected in
      Core.mark_irrelevant_goal e.core meta;
      term
  | _ -> (
      match Core.force e.core expected with
      | VPi (binder, domain, closure) when binder.visibility <> Explicit ->
          let inner = bind e ctx "" binder domain in
          Lam
            ( binder,
              check e inner expr
                (Core.instantiate e.core closure (VRigid (ctx.level, []))) )
      | reduced -> (
          match expr.form with
          | Parse.Underscore -> typed_meta e ctx expr.first reduced
          | Parse.Record_expr fields ->
              record_expression e ctx expr fields [] reduced
          | Parse.Record_from_modules (fields, modules) ->
              record_expression e ctx expr fields modules reduced
          | Parse.Record_update (original, fields) ->
              check_record_update e ctx expr original fields reduced
          | Parse.Ident | Parse.Raw_app _ ->
              check_tree e ctx (tree_of e ctx expr)
                (comparison_family e expected reduced)
          | _ ->
              let term, inferred = infer e ctx expr in
              check_implicit e ctx expr.first term inferred reduced))

(* Agda's [TacticAttributeNotAllowed]: only a function type's binders take
   a tactic. One on an explicit or instance binder is ignored first. *)
and refuse_tactic e visibility tactic =
  match hidden_tactic e visibility tactic with
  | None -> ()
  | Some (tactic : Parse.expr) ->
      fail e tactic.first "The @tactic attribute is not allowed here"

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
            (Some (text e argument), None)
        | _ -> (None, pattern)
      in
      let matches (binder : binder) =
        binder.visibility = visibility
        &&
        match argument with
        | None -> true
        | Some argument -> String.equal binder.name argument
      in
      match Core.force e.core expected with
      | VPi (binder, domain, closure) ->
          if matches binder && erased && not binder.erased then
            unsupported e name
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
                  unify e ctx name written domain;
                  share_annotation annotation written rest
            in
            Sizes.require_inhabited_domain e ctx token domain;
            let inner =
              bind e ctx
                (if spelling = "_" then "" else spelling)
                { binder with name = spelling }
                domain
            in
            let expected =
              Core.instantiate e.core closure (VRigid (ctx.level, []))
            in
            let term =
              match pattern with
              | None ->
                  check_lambda_tail ?continuation ~shared e inner token rest
                    body expected
              | Some pattern ->
                  if irrelevant || binder.irrelevant then
                    unsupported e name
                      "an irrelevant pattern in a lambda binder";
                  Binders.scoped_pattern ~lambda:true e inner pattern domain
                    (fun inner ->
                      check_lambda ?continuation ~shared e inner token rest body
                        expected)
            in
            Lam ({ binder with name = spelling }, term))
          else if binder.visibility <> Explicit then
            let inner = bind e ctx "" binder domain in
            Lam
              ( binder,
                check_lambda ?continuation ~shared e inner token names body
                  (Core.instantiate e.core closure (VRigid (ctx.level, []))) )
          else
            fail e name "this binder is hidden but the expected argument is not"
      | VBlocked (_, _, blocker)
        when blocker >= 0 && Instances.resolve_blocker e blocker ->
          check_lambda ?continuation ~shared e ctx token names body expected
      | VFlex _ when Option.is_some argument ->
          fail e name "a named lambda binder needs a known function type"
      | VFlex _ as flexible -> (
          match
            refine_to_function e ctx name
              {
                name = spelling;
                visibility;
                irrelevant = false;
                erased = false;
                tactic = None;
                transport_levels = Unknown_levels;
              }
              flexible
          with
          | Some expected ->
              check_lambda ?continuation ~shared e ctx token names body expected
          | None ->
              fail e name
                ("a lambda cannot have the type " ^ show e ctx flexible))
      | other when path_type e other <> None ->
          let _, family, x, y = Option.get (path_type e other) in
          if annotation <> None then
            fail e name
              ("a lambda with a typed binder is a function, but the expected \
                type is the path type " ^ show e ctx other);
          if
            visibility <> Explicit || irrelevant || Option.is_some argument
            || Option.is_some pattern
          then fail e name "a path lambda binds one explicit interval variable";
          let binder = { (Core.explicit spelling) with name = spelling } in
          let inner =
            bind e ctx
              (if spelling = "_" then "" else spelling)
              binder (interval_type e name)
          in
          let target = Core.apply e.core family (VRigid (ctx.level, [])) in
          let body =
            check_lambda_tail ?continuation ~shared e inner token rest body
              target
          in
          path_boundary e ctx name family body x y;
          Lam (binder, body)
      | other ->
          fail e name ("a lambda cannot have the type " ^ show e ctx other))

and check_lambda_tail ?continuation ~shared e inner token rest body target =
  match rest with
  | (name, _, Explicit, None, false, false, None, None) :: more
    when Options.cubical e.options <> `None
         && Option.is_none continuation
         && (match Core.force e.core target with
            | VFlex _ -> true
            | t when more = [] && Option.is_some (path_type e t) -> (
                (* A grouped [λ p i → f (p i)] needs the same check as
                   [λ p → λ i → f (p i)]. Its result is already a path,
                   but a later operand can decide whether [p] is one too. *)
                match body.form with
                | Parse.Raw_app ({ form = Parse.Ident; _ } :: args) ->
                    let pending =
                      pending_interval_argument e inner (text e name)
                    in
                    pending body || List.exists pending args
                | _ -> false)
            | _ -> false)
         && List.for_all
              (fun binder ->
                Core.tick e.core;
                match binder with
                | _, _, Explicit, None, false, false, None, None -> true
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
  erased_position e true (fun () ->
      eval e ctx (fst (check_type e ctx annotation)))

(* A path lambda's body, under its interval variable, must be [x] at [i0]
   and [y] at [i1]. *)
and path_boundary e ctx token family body x y =
  List.iter
    (fun (name, expected) ->
      let endpoint =
        match builtin e name with
        | Some id -> VDef (id, [])
        | None -> fail e token ("a path needs the " ^ name ^ " builtin")
      in
      let actual = Core.eval e.core (endpoint :: ctx.env) body in
      Core.set_origin e.core token;
      try Core.equate e.core ctx.level actual expected
      with Mismatch ->
        fail e token
          (Printf.sprintf "%s != %s of type %s" (show e ctx actual)
             (show e ctx expected)
             (show e ctx (Core.apply e.core family endpoint))))
    [ ("IZERO", x); ("IONE", y) ]

(* Upstream's [checkPrimTrans]. [primTransp {ℓ} A φ] must be applied at
   least to its line and formula, and the line must be constant where [φ]
   holds: under each assignment of endpoints that makes [φ] [i1], [A] equals
   [λ _ → A i0]. Every application of a Kan operation that the elaborator
   builds from source passes here. *)
and check_kan_application e ctx token term =
  let rec spine term arguments =
    match term with
    | App (fn, argument) -> spine fn (argument :: arguments)
    | head -> (head, arguments)
  in
  match spine term [] with
  | Def id, arguments -> (
      match (Core.global e.core id).definition with
      | Primitive (Kan (Glue equiv_fun, names)) -> (
          match arguments with
          | la :: lt :: type_ :: face :: family :: equiv :: side :: base :: _ ->
              glue_boundary e ctx token names face side base (fun at value ->
                  Core.glue_image e.core equiv_fun (at la) (at lt) (at type_)
                    (at family) (at equiv) value)
          | _ -> fail e token (text e token ^ " must be fully applied"))
      | Primitive (Kan (Glue_universe transport, names)) -> (
          match arguments with
          | level :: face :: family :: _ :: side :: base :: _ ->
              glue_boundary e ctx token names face side base (fun at value ->
                  Core.transport_back e.core names transport (at level)
                    (at family) value)
          | _ -> fail e token (text e token ^ " must be fully applied"))
      | Primitive (Kan (Transport, names)) -> (
          match arguments with
          | level :: family :: face :: _ ->
              transport_side_condition e ctx token names level family face
          | _ -> fail e token (text e token ^ " must be fully applied"))
      | Primitive (Kan (Homogeneous_composition, names)) -> (
          match arguments with
          | _ :: type_ :: face :: sides :: base :: _ ->
              composition_base_condition e ctx token names type_ face sides base
          | _ -> fail e token (text e token ^ " must be fully applied"))
      | Primitive (Kan (Composition _, names)) -> (
          (* Upstream's [checkPrimComp]: the same condition at [A i0]. *)
          match arguments with
          | _ :: family :: face :: sides :: base :: _ ->
              let type_ = App (family, Def names.endpoints.zero) in
              composition_base_condition e ctx token names type_ face sides base
          | _ -> fail e token (text e token ^ " must be fully applied"))
      | _ -> ())
  | _ -> ()

and glue_boundary e ctx token names face side base image =
  List.iter
    (fun restricted ->
      let at term = Core.eval e.core restricted.env term in
      let value = Core.apply e.core (at side) (VDef (Core.erased, [])) in
      let back = image at value in
      let base = at base in
      Core.set_origin e.core token;
      try Core.equate e.core ctx.level base back
      with Mismatch ->
        fail e token
          (Printf.sprintf "%s != %s on the glue face" (show e restricted base)
             (show e restricted back)))
    (face_contexts e ctx token names face)

and transport_side_condition e ctx token names level family face =
  let core = e.core in
  List.iter
    (fun restricted ->
      let line = Core.eval core restricted.env family in
      let fresh = VRigid (ctx.level, []) in
      let left = Core.apply core line fresh in
      let right = Core.apply core line (endpoint names false) in
      Core.set_origin core token;
      try Core.equate core (ctx.level + 1) left right
      with Mismatch ->
        let inner =
          bind e restricted "i" (Core.explicit "i") (interval_type e token)
        in
        let sort =
          VSort
            (VUniverse
               (Core.apply core (Core.eval core restricted.env level) fresh))
        in
        fail e token
          (Printf.sprintf "%s != %s of type %s" (show e inner left)
             (show e inner right) (show e inner sort)))
    (face_contexts e ctx token names face)

(* Upstream's [checkPrimHComp]: [u i0] equals [λ _ → a] as a partial element
   of [Partial φ A], that is, wherever [φ] holds. *)
and composition_base_condition e ctx token names type_ face sides base =
  let core = e.core in
  List.iter
    (fun restricted ->
      let at term = Core.eval core restricted.env term in
      let side =
        Core.apply core
          (Core.apply core (at sides) (endpoint names false))
          (VDef (Core.erased, []))
      in
      let base = at base in
      Core.set_origin core token;
      try Core.equate core ctx.level base side
      with Mismatch ->
        fail e token
          (Printf.sprintf "%s != %s of type %s" (show e restricted base)
             (show e restricted side)
             (show e restricted (at type_))))
    (face_contexts e ctx token names face)

and endpoint names positive =
  VDef ((if positive then names.endpoints.one else names.endpoints.zero), [])

(* A constructor pattern may refine an earlier slot with a term
   containing a later interval coordinate. Refresh from the first
   such definition so dependent sibling fields see the endpoint. *)
and refine_face e (ctx : ctx) slot value =
  let rec earliest lower level = function
    | [] -> lower
    | item :: rest ->
        Core.tick e.core;
        let lower =
          match item with
          | VRigid (i, []) when i <> slot -> lower
          | VDef (_, []) | VCon (_, []) | VLit _ -> lower
          | _ when level < lower && mentions e ctx slot item -> level
          | _ -> lower
        in
        earliest lower (level - 1) rest
  in
  let flexible = earliest slot (ctx.level - 1) ctx.env in
  refine e ctx ~flexible slot value

(* Upstream's [forallFaceMaps]: each conjunction of the formula's normal
   form gives the endpoints of its variables, and the context where they
   hold. Contradictory conjunctions give none. Other atoms are ignored when
   no metavariable blocks them, which only strengthens a check. *)
and face_contexts e ctx token names face =
  let core = e.core in
  (* The sides can be a postponed system. Its expected type now fixes
     the leading binder and checking its clauses determines the face. *)
  let formula = eval e ctx face in
  (match Core.force core formula with
  | (VFlex _ | VBlocked _) when e.constructor_obligations <> [] ->
      settle e;
      ignore (settle_constructors e)
  | _ -> ());
  let inspect atom =
    match Core.force core atom with
    | VFlex _ | VBlocked _ ->
        unsupported e token
          (text e token ^ ": a formula that waits for a metavariable")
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
           && (match find_entity e pattern with
              | Some (Constructors _ | Synonym _ | Ambiguous _) -> false
              | _ -> true)
           && (face_clause { clause with patterns = rest }
              || leading_variable e [ { clause with patterns = rest } ] <> None
              ) ->
        Some (text e pattern.first)
    | ({ form = Parse.Underscore; _ } as pattern) :: (_ :: _ as rest)
      when face_clause { clause with patterns = rest }
           || leading_variable e [ { clause with patterns = rest } ] <> None ->
        Some (text e pattern.first)
    | _ -> None
  in
  match List.map variable clauses with
  | Some name :: rest when List.for_all (( = ) (Some name)) rest -> Some name
  | _ -> None

and check_variable_then_system e ctx (expr : Parse.expr) clauses expected =
  let name = Option.get (leading_variable e clauses) in
  match Core.force e.core expected with
  | VPi (binder, domain, closure) when binder.visibility = Explicit ->
      let binder = { binder with name } in
      let inner = bind e ctx (if name = "_" then "" else name) binder domain in
      let rest =
        List.map
          (fun (clause : Parse.lam_clause) ->
            { clause with patterns = List.tl clause.patterns })
          clauses
      in
      let body =
        check e inner
          { expr with form = Parse.Ext_lambda (None, rest) }
          (Core.instantiate e.core closure (VRigid (ctx.level, [])))
      in
      Lam (binder, body)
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
  let core = e.core in
  let known name =
    match builtin e name with
    | Some id -> id
    | None -> fail e token ("a system needs the " ^ name ^ " builtin")
  in
  let is_one =
    match builtin e "ISONE" with
    | Some id -> id
    | None -> unsupported e token "cubical face constraints"
  in
  let interval = known "INTERVAL" in
  let binder, domain, face, closure =
    match Core.force core expected with
    | VPi (binder, domain, closure)
      when binder.irrelevant && binder.visibility = Explicit -> (
        match Core.force core domain with
        | VDef (id, [ EApp face ]) when id = is_one ->
            (binder, domain, face, closure)
        | _ ->
            fail e token
              ("a system needs a partial element type, not "
             ^ show e ctx expected))
    | _ ->
        fail e token
          ("a system needs a partial element type, not " ^ show e ctx expected)
  in
  let zero = known "IZERO" and one = known "IONE" in
  let literal (pattern : Parse.expr) =
    match pattern.form with
    | Parse.Paren { form = Parse.Equal (variable, endpoint); _ } ->
        let index =
          match variable.form with
          | Parse.Ident when variable.first = variable.last ->
              lookup ctx (text e variable.first)
          | _ -> -1
        in
        let value = eval e ctx (check e ctx endpoint (VDef (interval, []))) in
        let positive =
          match Core.force core value with
          | VDef (id, []) when id = one -> true
          | VDef (id, []) when id = zero -> false
          | _ ->
              unsupported e endpoint.first
                "a face constraint whose endpoint is not i0 or i1"
        in
        if index < 0 then
          (* Setting a join to zero, for example, fixes both operands.
             A disjunction cannot describe a single clause context. *)
          let term = check e ctx variable (VDef (interval, [])) in
          let face =
            if positive then term else App (Def (known "primINeg"), term)
          in
          let refuse () =
            unsupported e variable.first
              "a face constraint that is not a single conjunction of interval \
               variables"
          in
          match Core.interval_form core (eval e ctx face) with
          | [ (_ :: _ as atoms) ] ->
              List.map
                (fun (atom, polarity) ->
                  Core.tick core;
                  match Core.force core atom with
                  | VRigid (slot, [])
                    when slot >= 0 && slot < ctx.level && slot_bound ctx slot ->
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
            match List.nth ctx.env index with
            | VRigid (level, [])
              when level >= 0 && level < slot && slot_bound ctx level
                   &&
                   match slot_value ctx level with
                   | VRigid (actual, []) -> actual = level
                   | _ -> false ->
                level
            | value -> (
                match Core.force core value with
                | VRigid (level, []) when level = slot -> slot
                | _ ->
                    unsupported e variable.first
                      "a face constraint on a variable that already has a value"
                )
          in
          (match Core.force core (slot_type ctx slot) with
          | VDef (id, []) when id = interval -> ()
          | other ->
              fail e variable.first
                (Printf.sprintf "%s is not of type I, but of type %s"
                   (text e variable.first) (show e ctx other)));
          [ (coordinate, positive) ]
    | _ -> raise (Internal "face constraint")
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
        refine_face e ctx slot (VDef ((if positive then one else zero), [])))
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
              unsupported e first.first
                "a face whose constraints contradict each other"
        in
        let body =
          match clause.body with
          | Some body -> body
          | None ->
              (* Only a clause with an absurd pattern has no body. *)
              raise (Internal "a face clause without a body")
        in
        let inner = restrict literals in
        let proof = Core.instantiate core closure (VDef (Core.erased, [])) in
        let inner = bind e inner "" binder (refresh e inner domain) in
        let term = check e inner body (refresh e inner proof) in
        (literals, term))
      clauses
  in
  let variable slot = Var (ctx.level - 1 - slot) in
  let operation id left right = App (App (Def id, left), right) in
  let formula literals =
    match
      List.map
        (fun (slot, positive) ->
          if positive then variable slot
          else App (Def (known "primINeg"), variable slot))
        literals
    with
    | first :: rest -> List.fold_left (operation (known "primIMin")) first rest
    | [] -> raise (Internal "empty face")
  in
  let faces = List.map (fun (literals, _) -> formula literals) checked in
  let join = known "primIMax" in
  let covered =
    match faces with
    | first :: rest -> List.fold_left (operation join) first rest
    | [] -> raise (Internal "empty system")
  in
  (match Core.equate core ctx.level face (eval e ctx covered) with
  | () -> ()
  | exception Mismatch ->
      fail e token
        (Printf.sprintf "%s != %s of type I" (show e ctx face)
           (show_term e ctx covered)));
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
                  Core.eval core (VDef (Core.erased, []) :: shared.env) term
                in
                let left = at term and right = at other in
                Core.set_origin core token;
                try Core.equate core ctx.level left right
                with Mismatch -> (
                  let type_ =
                    refresh e shared
                      (Core.instantiate core closure (VDef (Core.erased, [])))
                  in
                  try
                    Core.equate_argument core
                      ~variable_type:(stack_ fun slot -> slot_type shared slot)
                      ctx.level type_ left right
                  with Mismatch ->
                    fail e token
                      (Printf.sprintf "%s != %s of type %s" (show e shared left)
                         (show e shared right) (show e shared type_)))))
          rest;
        agree rest
  in
  agree checked;
  let erased = Def Core.erased in
  (* The kernel rechecks a postponed solution. Keep the result family
     of primPOr available for inferring its type in that check. *)
  let family =
    lazy
      (Lam
         ( binder,
           Core.quote core (ctx.level + 1)
             (Core.instantiate core closure (VRigid (ctx.level, []))) ))
  in
  let rec system = function
    | [ ((_, term), _) ] -> Lam (binder, term)
    | ((_, term), face) :: rest ->
        let others =
          match List.map snd rest with
          | first :: more -> List.fold_left (operation join) first more
          | [] -> raise (Internal "empty system")
        in
        List.fold_left
          (fun fn argument -> App (fn, argument))
          (Def (known "primPOr"))
          [
            erased;
            face;
            others;
            Lazy.force family;
            Lam (binder, term);
            system rest;
          ]
    | [] -> raise (Internal "empty system")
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
    match Core.force e.core type_ with
    | VFlex _ -> true
    | VPi (binder, domain_type, closure) ->
        if binder.visibility = Explicit then
          (match Core.force e.core domain_type with
          | VFlex _ -> true
          | VDef (data, _ :: _) as value when record_patterns -> (
              (* A known record head can hide a field whose type is still
                 open. In [(_ , refl)] a later operand can supply the
                 family of the second projection before the nested split. *)
              match datatype_of e data with
              | Some { record = true; defined = true; _ } ->
                  term_has_meta e (Core.quote e.core level value)
              | _ -> false)
          | _ -> false)
          ||
          (* The result can depend on what the match learns, so it waits for
             the result as well. *)
          match
            Core.force e.core
              (Core.instantiate e.core closure (VRigid (level, [])))
          with
          | VFlex _ -> true
          | _ -> false
        else
          domain (level + 1)
            (Core.instantiate e.core closure (VRigid (level, [])))
    | _ -> false
  in
  domain ctx.level expected

and waits_for_domain e ctx (clauses : Parse.lam_clause list) expected =
  let rec matches (pattern : Parse.expr) =
    match pattern.form with
    | Parse.Underscore | Parse.Braces _ | Parse.Double_braces _ -> false
    | Parse.Paren inner -> matches inner
    | Parse.Ident when pattern.first = pattern.last -> (
        match find_entity e pattern with
        | Some (Constructors _ | Synonym _ | Ambiguous _) -> true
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
  let clause_matches (clause : Parse.lam_clause) =
    match clause.patterns with
    | [] -> false
    | [ pattern ] -> matches pattern
    (* The first atom of a mixfix constructor such as [ p ] can look
       like a variable. Use the same reading as the eventual split. *)
    | atoms ->
        (* A variable can precede a copattern. Its use determines whether
           the variable opens a path and which record the field projects. *)
        Patterns.clause_projects e ctx clause
        || first_match (resolve_pattern_arguments e ctx atoms)
  in
  (* A written hidden constructor can split before the first visible
     domain. Later operands may determine the hidden carrier. Follow only
     aligned binders and leave implicit insertion to clause checking. *)
  let rec hidden level type_ (patterns : Parse.expr list) =
    match patterns with
    | ({ form = Braces _ | Double_braces _; _ } as atom) :: rest -> (
        Core.tick e.core;
        let visibility, _, inner = Patterns.with_argument atom in
        match Core.force e.core type_ with
        | VFlex _ -> matches inner
        | VPi (binder, domain, body) when visibility = binder.visibility ->
            (matches inner
            &&
            match Core.force e.core domain with VFlex _ -> true | _ -> false)
            || rest <> []
               && hidden (level + 1)
                    (Core.instantiate e.core body (VRigid (level, [])))
                    rest
        | _ -> false)
    | _ -> false
  in
  List.exists
    (fun (c : Parse.lam_clause) -> hidden ctx.level expected c.patterns)
    clauses
  || waits_for_telescope ~record_patterns:true e ctx expected
     && List.exists clause_matches clauses

and postpone_lambda e ctx (expr : Parse.expr) expected =
  Core.set_origin e.core expr.first;
  let constructor_meta = Core.meta_count e.core in
  let term = typed_meta e ctx expr.first expected in
  e.constructor_obligations <-
    {
      constructor_ctx = ctx;
      constructor_meta;
      constructor_placeholder = eval e ctx term;
      constructor_type = expected;
      constructor_token = expr.first;
      constructor_candidates = [];
      constructor_operands =
        Postponed_lambda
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
  | VUniverse d, VUniverse c when Options.cubical e.options <> `None -> (
      match (Core.force e.core d, Core.force e.core c) with
      | VLevel (d, []), VLevel (c, []) ->
          { binder with transport_levels = Closed_levels (d, c) }
      | d, c ->
          (* A nested arrow contributes a join. Its atoms must be available
             outside this Pi. Count the maxima and successors copied into
             each binder, including repeated joins in long arrow chains. *)
          let variable = function
            | VRigid (i, []) -> i >= 0 && i < depth
            (* At the top level a generalized level has no arguments.
               Generalization abstracts the evidence along with the Pi. *)
            | VFlex (id, []) -> (
                match e.generalizing with
                | Some g -> g.outer.level = 0 && id >= g.mark
                | None -> false)
            (* A level inferred from a hidden argument can be waiting
               for its type obligation. Only copy its identity substitution
               on this outer context, never an application to the Pi input. *)
            | VFlex (id, (_ :: _ as spine))
              when depth < e.core.max_depth
                   && (not (Core.meta_frozen e.core id))
                   &&
                   match e.generalizing with
                   | Some g -> id >= g.mark
                   | None -> true ->
                Core.charge e.core depth;
                Core.full_context depth spine
            | _ -> false
          in
          let available = function
            | VLevel (constant, atoms) ->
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
            { binder with transport_levels = Open_levels (line d, line c) }
          else binder)
  | _ -> binder

(* A nondependent arrow contributes a binder to the resulting Pi, but
   its codomain is checked outside that binder. Shift each component
   of a chain once, after checking it in the source context. *)
and under_arrows e ctx count term =
  if count = 0 || ctx.level = 0 then term
  else
    Quotation.map_variables e.core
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
        (inner, Instance)
    | Parse.Braces ({ form; _ } as inner)
      when match form with Parse.Named _ -> false | _ -> true ->
        (inner, Implicit)
    | _ -> (domain, Explicit)
  in
  let domain_term, domain_sort =
    erased_position e erased (fun () -> check_type e ctx domain)
  in
  let domain_value = eval e ctx domain_term in
  let irrelevant =
    irrelevant || proposition_domain e ctx domain_sort domain_value
  in
  let binder = { (Core.explicit "_") with visibility; irrelevant; erased } in
  let codomain_term, codomain_sort = arrow_tail e ctx (count + 1) codomain in
  let binder =
    function_binder e ctx.level count binder domain_sort codomain_sort
  in
  ( Pi (binder, under_arrows e ctx count domain_term, codomain_term),
    function_sort e ctx expr.first domain_sort codomain_sort )

and check_type e ctx expr = arrow_tail e ctx 0 expr

and arrow_tail e ctx count (expr : Parse.expr) =
  Core.set_origin e.core expr.first;
  match expr.form with
  | Parse.Paren inner -> arrow_tail e ctx count inner
  | Parse.Erased_arrow (_, domain, codomain) ->
      arrow_type e ctx count expr ~erased:true domain codomain
  | Parse.Arrow (domain, codomain) ->
      arrow_type e ctx count expr ~erased:false domain codomain
  | _ when count > 0 ->
      let term, sort = check_type e ctx expr in
      (under_arrows e ctx count term, sort)
  | Parse.Pi (bindings, body) -> pi_type e ctx (lambda_names e bindings) body
  | _ -> (
      (* What is not a function type is a term; the sorts in it are used. *)
      let unused = e.sorts_unused in
      e.sorts_unused <- false;
      let term, type_ =
        if clause_operand expr then
          (* A lambda with clauses needs its whole type, which later
             operands can settle: checking against a type to be found
             lets it wait for them, as inference in order would not. *)
          let type_ = eval e ctx (fresh_meta e ctx) in
          let term = check e ctx expr type_ in
          (term, type_)
        else
          let term, type_ = infer e ctx expr in
          insert_implicit e ctx term type_
      in
      e.sorts_unused <- unused;
      match Core.force e.core type_ with
      | VSort sort -> (term, sort)
      | VFlex _ ->
          let sort = Sizes.open_sort e (fresh_universe_level e ctx) in
          unify e ctx expr.first type_ (VSort sort);
          (term, sort)
      | other -> fail e expr.first (show e ctx other ^ " is not a sort"))

(* Agda's check of an instance binder's type ([getOutputTypeName]): under its
   hidden and instance binders it must end in a name or a variable, else
   instance search never uses it. *)
and instance_domain e ctx (annotation : Parse.expr) domain =
  let rec instance_type_warning level type_ =
    match Core.force e.core type_ with
    | VPi ({ visibility = Implicit | Instance; _ }, _, closure) ->
        instance_type_warning (level + 1)
          (Core.instantiate e.core closure (VRigid (level, [])))
    | VPi _ -> Some Warnings.InstanceArgWithExplicitArg
    | VSort _ -> Some Warnings.InstanceNoOutputTypeName
    | _ -> None
  in
  match instance_type_warning ctx.level domain with
  | Some Warnings.InstanceArgWithExplicitArg ->
      warn e annotation.first InstanceArgWithExplicitArg
        "Instance arguments with explicit arguments are never considered by \
         instance search, so having this instance argument has no effect."
  | Some warning ->
      warn e annotation.first warning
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
      Core.set_origin e.core name;
      (* Agda's [checkTacticAttribute]: a tactic is checked against
         [Term → TC ⊤] before the domain, in the context of the binder. *)
      let tactic =
        Option.map
          (fun (tactic : Parse.expr) ->
            check e ctx tactic
              (eval e ctx (Quotation.tactic_type e tactic.first)))
          (hidden_tactic e visibility tactic)
      in
      let domain_term, domain_sort, domain, shared =
        (* The domain of an erased argument is checked in compile-time mode. *)
        erased_position e erased @@ fun () ->
        match annotation with
        | Some annotation ->
            let term, sort, domain =
              match shared with
              | Some (previous, (domain, sort)) when previous == annotation ->
                  (quote e ctx domain, sort, domain)
              | _ ->
                  let term, sort = check_type e ctx annotation in
                  (term, sort, eval e ctx term)
            in
            if visibility = Instance then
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
            let term = fresh_meta e ctx in
            (term, None, eval e ctx term, None)
        | None ->
            let sort = Sizes.open_sort e (fresh_universe_level e ctx) in
            let term = typed_meta e ctx name (VSort sort) in
            (term, Some sort, eval e ctx term, None)
      in
      let irrelevant =
        irrelevant
        ||
        match domain_sort with
        | Some sort -> proposition_domain e ctx sort domain
        | None -> false
      in
      let label, pattern =
        match pattern with
        | Some { Parse.form = Parse.Named (label, _); _ } -> (text e label, None)
        | _ -> (spelling, pattern)
      in
      let binder =
        { (Core.explicit label) with visibility; irrelevant; erased; tactic }
      in
      refuse_tactic_binder e name binder;
      let inner =
        bind e ctx (if spelling = "_" then "" else spelling) binder domain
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
            match Option.map (Core.force e.core) (type_of e ctx domain) with
            | Some (VSort sort) -> sort
            | _ ->
                Core.set_origin e.core name;
                let sort = VUniverse (fresh_universe_level e ctx) in
                expect_meta_type ~binder:true e ctx name domain (VSort sort);
                sort)
      in
      let binder =
        function_binder e ctx.level 0 binder domain_sort codomain_sort
      in
      ( Pi (binder, domain_term, codomain_term),
        function_sort e ctx name domain_sort codomain_sort )

and infer e ctx (expr : Parse.expr) =
  Core.tick e.core;
  Core.set_origin e.core expr.first;
  match expr.form with
  | Parse.Paren inner -> infer e ctx inner
  | Parse.Idiom alternatives -> infer_tree e ctx (idiom e ctx expr alternatives)
  | Parse.Do (statements, result) ->
      let statements = do_statements e ctx expr statements result in
      infer_do e ctx expr statements result
  | Parse.Do_continuation (statements, result) ->
      infer_do e ctx expr statements result
  | Parse.Ident | Parse.Raw_app _ -> infer_tree e ctx (tree_of e ctx expr)
  | Parse.Literal -> (
      let kind = Lex.kind e.tokens expr.first in
      match kind with
      | Lex.Decimal | Lex.Natural | Lex.Negative -> (
          match builtin e "NATURAL" with
          | Some nat ->
              let magnitude = nat_literal e expr.first in
              let negative =
                kind = Lex.Negative && not (natural_zero magnitude)
              in
              let converter =
                if negative then Interface.From_neg else Interface.From_nat
              in
              literal_application e ctx expr converter (Lit magnitude)
                (VDef (nat, []))
          | None ->
              fail e expr.first
                "natural literals need the NATURAL builtin (Agda.Builtin.Nat)")
      | Lex.String | Lex.Character -> (
          match Lex.literal e.tokens expr.first with
          | Error message -> fail e expr.first message
          | Ok decoded -> (
              let name, term =
                match decoded with
                | Lex.Text bytes -> ("STRING", Core.text bytes)
                | Lex.Scalar scalar ->
                    if scalar >= 0xd800 && scalar <= 0xdfff then
                      fail e expr.first
                        "a character literal cannot be a surrogate";
                    ("CHAR", Character scalar)
              in
              match builtin e name with
              | Some id ->
                  if name = "STRING" then
                    literal_application e ctx expr Interface.From_string
                      (Lit term)
                      (VDef (id, []))
                  else (Lit term, VDef (id, []))
              | None ->
                  fail e expr.first
                    ("this literal needs the " ^ name ^ " builtin")))
      | _ -> raise (Internal "literal token"))
  | Parse.Pi _ | Parse.Arrow _ ->
      let term, sort = check_type e ctx expr in
      (term, VSort sort)
  | Parse.Erased_arrow _ ->
      let term, sort = check_type e ctx expr in
      (term, VSort sort)
  | Parse.Underscore ->
      (* The type of an underscore is unknown too, but the two stay linked:
         the type of its solution determines it. *)
      let type_ = eval e ctx (fresh_meta e ctx) in
      (typed_meta e ctx expr.first type_, type_)
  | Parse.Lambda (bindings, body) ->
      infer_lambda e ctx expr.first (lambda_names e bindings) body
  | Parse.Let (declarations, body) ->
      e.hooks.local_block_term e ctx declarations (fun ctx -> infer e ctx body)
  | Parse.Question -> fail e expr.first "unsolved goal"
  | Parse.Absurd_lambda _ ->
      fail e expr.first "a pattern-matching lambda needs an expected type"
  | Parse.Ext_lambda _ ->
      (* As Agda's [inferExpr], a lambda with clauses is checked against a
         new type metavariable. It waits until a use fixes that type. *)
      let type_ = eval e ctx (fresh_meta e ctx) in
      (check e ctx expr type_, type_)
  | Parse.Record_expr fields -> infer_record_expression e ctx expr fields []
  | Parse.Record_from_modules (fields, modules) ->
      infer_record_expression e ctx expr fields modules
  | Parse.Record_update (original, fields) ->
      infer_record_update e ctx expr original fields
  | Parse.Braces _ | Parse.Double_braces _ | Parse.Named _ ->
      fail e expr.first "a hidden argument is not expected here"
  | Parse.Dot _ | Parse.As _ | Parse.Absurd | Parse.Ellipsis ->
      fail e expr.first "this pattern syntax is not an expression"
  | Parse.Equal _ -> unsupported e expr.first "cubical face constraints"
  | Parse.Quote -> unsupported e expr.first "reflection"
  | Parse.Float -> (
      match builtin e "FLOAT" with
      | None ->
          fail e expr.first "a floating-point literal needs the FLOAT builtin"
      | Some id -> (
          let first = Lex.token e.tokens expr.first
          and last = Lex.token e.tokens expr.last in
          let length = last.#start + last.#length - first.#start in
          if length > 4096 then raise (Resource_exhausted Literal);
          Core.charge e.core length;
          let spelling = Parse.name_text e.tokens expr in
          match float_of_string_opt spelling with
          | Some value -> (Lit (Float value), VDef (id, []))
          | None -> fail e expr.first "invalid floating-point literal"))
  | Parse.Generated key ->
      let type_ = eval e ctx (fresh_meta e ctx) in
      (generated e key ctx type_, type_)

and literal_application e ctx (expr : Parse.expr) converter raw type_ =
  let id = literal_converter e converter in
  if id >= 0 then
    let head, converter_type = global_reference e ctx id 0 in
    let tree = Mixfix.Leaf expr in
    let argument =
      {
        (argument_of e tree) with
        arg_checker =
          Some
            (fun ctx expected ->
              unify e ctx expr.first type_ expected;
              raw);
      }
    in
    apply_arguments e ctx expr.first head converter_type [ argument ]
  else if converter = Interface.From_neg then
    fail e expr.first "negative literals need the FROMNEG builtin"
  else (raw, type_)

and infer_do e ctx (origin : Parse.expr) statements result =
  match (statements, result) with
  | [], Parse.Do_result value -> infer e ctx value
  | Parse.Do_let (_, declarations) :: rest, _ ->
      e.hooks.local_block_term e ctx declarations (fun ctx ->
          infer_do e ctx origin rest result)
  | _ ->
      let term, type_, arguments = do_step e ctx origin statements result in
      apply_arguments e ctx origin.first term type_ arguments

and check_do e ctx (origin : Parse.expr) statements result expected =
  match (statements, result) with
  | [], Parse.Do_result value -> check e ctx value expected
  | Parse.Do_let (_, declarations) :: rest, _ ->
      fst
        (e.hooks.local_block_term e ctx declarations (fun ctx ->
             (check_do e ctx origin rest result expected, expected)))
  | _ -> (
      Core.tick e.core;
      Core.set_origin e.core origin.first;
      match Core.force e.core expected with
      | VPi (binder, domain, closure) when binder.visibility <> Explicit ->
          let inner = bind e ctx "" binder domain in
          Lam
            ( binder,
              check_do e inner origin statements result
                (Core.instantiate e.core closure (VRigid (ctx.level, []))) )
      | expected ->
          let term, type_, arguments = do_step e ctx origin statements result in
          check_application ~check:check_argument ~apply:apply_arguments e ctx
            origin.first term type_ arguments expected)

and do_step e ctx (origin : Parse.expr) statements result =
  (* Parenthesized operands preserve the block's grouping and prevent an
     operand from becoming an implicit argument or a postfix projection. *)
  let parenthesize (expr : Parse.expr) = { expr with form = Paren expr } in
  let explicit ?(arg_binders = []) (expr : Parse.expr) arg_checker =
    {
      arg_visibility = Explicit;
      arg_name = None;
      arg_tree = Mixfix.Leaf (parenthesize expr);
      arg_binders;
      arg_checker;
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
      { patterns = [ pattern ]; body = Some (continued rest) } :: alternatives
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
        raise (Internal "a do step must be an operator application")
    | Parse.Do_then value :: rest, _ ->
        ("_>>_", value.first, value, explicit (continued rest) None)
    | Parse.Do_bind { name; arrow; value } :: rest, _ ->
        let spelling = binder_spelling e name in
        let binder : Parse.expr = { first = name; last = name; form = Ident } in
        let continuation ctx expected =
          let names =
            [ (name, spelling, Explicit, None, false, false, None, None) ]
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
  match head_of_name e ctx token name with
  | Head_term (term, type_) ->
      (term, type_, [ explicit value None; continuation ])
  | _ -> unsupported e token "non-function operator in do notation"

and infer_lambda ?(shared = None) e ctx token names body =
  match names with
  | [] -> (
      (* Agda checks the body against a new metavariable, which inserts the
         trailing hidden and instance arguments of a name or application. *)
      let term, type_ = infer e ctx body in
      match body.form with
      | Parse.Ident | Parse.Raw_app _ -> insert_implicit e ctx term type_
      | _ -> (term, type_))
  | (name, spelling, visibility, annotation, irrelevant, erased, pattern, tactic)
    :: rest ->
      refuse_tactic e visibility tactic;
      Core.set_origin e.core name;
      let domain, shared =
        match annotation with
        | Some annotation ->
            let domain =
              match shared with
              | Some (previous, domain) when previous == annotation -> domain
              | _ -> annotation_type e ctx annotation
            in
            (domain, share_annotation annotation domain rest)
        | None -> (eval e ctx (fresh_meta e ctx), None)
      in
      Sizes.require_inhabited_domain e ctx token domain;
      let binder =
        { (Core.explicit spelling) with visibility; irrelevant; erased }
      in
      let inner =
        bind e ctx (if spelling = "_" then "" else spelling) binder domain
      in
      (* [λ {A = X} → …] binds [X] for the hidden argument named [A]. *)
      let binder, pattern =
        match pattern with
        | Some { Parse.form = Parse.Named (argument, _); _ } ->
            ({ binder with name = text e argument }, None)
        | _ -> (binder, pattern)
      in
      let body_term, body_type =
        match pattern with
        | None -> infer_lambda ~shared e inner token rest body
        | Some pattern ->
            Binders.scoped_pattern ~lambda:true e inner pattern domain
              (fun inner -> infer_lambda ~shared e inner token rest body)
      in
      ( Lam (binder, body_term),
        VPi (binder, domain, { env = ctx.env; body = quote e inner body_type })
      )

and head_of_tree e ctx (tree : Parse.expr Mixfix.tree) =
  match tree with
  | Mixfix.Section_operand (origin, level) ->
      (head_of_local e ctx origin.last (ctx.level - level - 1), [])
  | Mixfix.Leaf atom when Option.is_some (macro_entity e ctx atom) ->
      let term, type_, rest = e.hooks.macro e ctx atom [] None in
      (Head_term (term, type_), List.map (argument_of e) rest)
  | Mixfix.Leaf atom -> (
      match head_of_atom e ctx atom with
      | Some head -> (head, [])
      | None ->
          let term, type_ = infer e ctx atom in
          (Head_term (term, type_), []))
  | Mixfix.Apply
      ( Mixfix.Leaf ({ form = Parse.Quote; _ } as keyword),
        Mixfix.Leaf name :: arguments )
    when text e keyword.first = "quote" ->
      let literal, type_ = Heads.name_literal e ctx keyword.first name in
      (Head_term (Lit literal, type_), List.map (argument_of e) arguments)
  | Mixfix.Apply
      (Mixfix.Leaf ({ form = Parse.Quote; _ } as keyword), quoted :: arguments)
    when text e keyword.first = "quoteTerm" ->
      (* Agda infers the quoted term, then reflects it. *)
      let term, type_ = infer_tree e ctx quoted in
      let reflected, term_type =
        Quotation.quote_term e ctx keyword.first term type_
      in
      (Head_term (reflected, term_type), List.map (argument_of e) arguments)
  | Mixfix.Apply
      (Mixfix.Leaf ({ form = Parse.Quote; _ } as keyword), tactic :: arguments)
    when text e keyword.first = "unquote" ->
      let type_ = eval e ctx (fresh_meta e ctx) in
      let term = e.hooks.unquote e ctx keyword.first tactic type_ in
      (Head_term (term, type_), List.map (argument_of e) arguments)
  | Mixfix.Apply (Mixfix.Leaf atom, arguments)
    when Option.is_some (macro_entity e ctx atom) ->
      let term, type_, rest = e.hooks.macro e ctx atom arguments None in
      (Head_term (term, type_), List.map (argument_of e) rest)
  | Mixfix.Apply (head, arguments) ->
      let head, earlier = head_of_tree e ctx head in
      (head, earlier @ List.map (argument_of e) arguments)
  | Mixfix.Section_ends (name, left, right, arguments) ->
      let left_name = text e left.last and right_name = text e right.last in
      let left_binder = Core.explicit left_name
      and right_binder = Core.explicit right_name in
      let left_type = eval e ctx (fresh_meta e ctx) in
      let left_ctx = bind e ctx "" left_binder left_type in
      let right_type = eval e left_ctx (fresh_meta e left_ctx) in
      let inner = bind e left_ctx "" right_binder right_type in
      let body, body_type =
        infer_tree e inner
          (Mixfix.Operator
             (name, left, section_ends_operands ctx.level left right arguments))
      in
      let codomain =
        Pi (right_binder, quote e left_ctx right_type, quote e inner body_type)
      in
      ( Head_term
          ( Lam (left_binder, Lam (right_binder, body)),
            VPi (left_binder, left_type, { env = ctx.env; body = codomain }) ),
        [] )
  | Mixfix.Section_holes (name, origin, holes, arguments) ->
      (* [C [_≈_]]: bind the open holes from left to right. *)
      let spelling = text e origin.last in
      let binder = Core.explicit spelling in
      let domain = eval e ctx (fresh_meta e ctx) in
      let inner = bind e ctx "" binder domain in
      let body, body_type =
        infer_tree e inner
          (section_first_hole ctx.level name origin holes arguments)
      in
      ( Head_term
          ( Lam (binder, body),
            VPi
              (binder, domain, { env = ctx.env; body = quote e inner body_type })
          ),
        [] )
  | Mixfix.Section
      (((Mixfix.Before | Mixfix.Within _) as side), name, origin, arguments) ->
      (* [(_∙ e)] and [[ e ,_]]: bind the missing operand without bringing
         a source name into scope. *)
      let spelling = text e origin.last in
      let binder = Core.explicit spelling in
      let domain = eval e ctx (fresh_meta e ctx) in
      let inner = bind e ctx "" binder domain in
      let body, body_type =
        infer_tree e inner
          (Mixfix.Operator
             (name, origin, section_operands ctx.level side origin arguments))
      in
      ( Head_term
          ( Lam (binder, body),
            VPi
              (binder, domain, { env = ctx.env; body = quote e inner body_type })
          ),
        [] )
  | Mixfix.Operator (name, origin, arguments)
    when match notation_entry e ctx name origin with
         | Some { entity = Notation _; _ } -> true
         | _ -> false -> (
      (* A notation from a [syntax] declaration: its target applied to the
         holes in the target's order, with the names in binder holes bound in
         the argument they belong to. A qualified one, as [x SR.≈⟨ p ⟩ y],
         is the notation of that module. *)
      match notation_entry e ctx name origin with
      | Some { entity = Notation notation; _ } ->
          let holes = Array.of_list arguments in
          let binder index =
            match holes.(index) with
            | Mixfix.Leaf
                ({ form = Parse.Ident | Parse.Underscore; _ } as atom :
                  Parse.expr)
              when atom.first = atom.last ->
                atom
            | Mixfix.Leaf ({ form = Parse.Paren _; _ } as atom) -> atom
            | tree ->
                fail e (tree_token e tree)
                  "this notation binds a variable here: a name is expected"
          in
          ( head_of_use e ctx origin.first notation.target,
            List.map
              (fun (visibility, arg_name, binders, body) ->
                {
                  arg_visibility = Operators.visibility_of visibility;
                  arg_name;
                  arg_tree = holes.(body);
                  arg_binders = List.map binder binders;
                  arg_checker = None;
                })
              notation.plan )
      | _ -> raise (Internal "not a notation"))
  | Mixfix.Operator (name, origin, arguments)
  | Mixfix.Section (Mixfix.After, name, origin, arguments) ->
      (* With the last operand missing, [(e ∙_)], this is the operator applied
         to the operands that are there. *)
      let head =
        if qualified_operator origin then
          match
            Option.bind (qualifier e origin) (fun scope ->
                Scope.find scope name)
          with
          | Some entry -> head_of_use e ctx origin.first entry.entity
          | None -> fail e origin.first ("not in scope: " ^ name)
        else head_of_name e ctx origin.first name
      in
      ( head,
        List.map
          (fun tree ->
            {
              arg_visibility = Explicit;
              arg_name = None;
              arg_tree = tree;
              arg_binders = [];
              arg_checker = None;
            })
          arguments )

(* An argument in which a notation binds names: a function of them. *)
and check_argument e ctx (argument : argument) expected =
  match argument.arg_checker with
  | Some checker -> checker ctx expected
  | None -> check_written_argument e ctx argument expected

and check_written_argument e ctx (argument : argument) expected =
  match argument.arg_binders with
  | [] -> check_tree ~as_operand:true e ctx argument.arg_tree expected
  | first :: _ as binders ->
      (* A syntax binder stands for an ordinary lambda, including a path
         lambda with both endpoint checks. Its body is already parsed. *)
      let names =
        List.map
          (fun (atom : Parse.expr) ->
            let spelling, pattern =
              match atom.form with
              | Parse.Paren inner -> ("_", Some inner)
              | _ -> (binder_spelling e atom.first, None)
            in
            (atom.first, spelling, Explicit, None, false, false, pattern, None))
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
    match Core.force e.core expected with
    | VDef (head, [ EApp content; EApp _ ]) when head = inf -> content
    | _ -> unsupported e token "♯ where the type ∞ A is not known yet"
  in
  let body = check_argument e ctx argument content in
  e.auxiliaries <- e.auxiliaries + 1;
  let name = Printf.sprintf "♯-%d" e.auxiliaries in
  let rec bound count tree =
    if count = 0 then tree else bound (count - 1) (Bind tree)
  in
  let prefix, (body, close_type, arguments) =
    match e.generalizing with
    | Some ({ created = _ :: _; _ } as g) ->
        (g.outer.level, e.hooks.capture_signature e ctx g body)
    | _ -> (ctx.level, (body, close ctx, []))
  in
  let arity = ctx.level + List.length arguments in
  let helper name type_ =
    add_closed_function e name (close_type (quote e ctx type_))
  in
  let forced = helper (name ^ "-♭") content in
  install e forced (bound arity (Body body));
  let delayed = helper name expected in
  install e delayed
    (bound arity
       (Copattern { record = inf; fields = Iarray.init 1 (fun _ -> forced) }));
  e.group <- (delayed, token) :: (forced, token) :: e.group;
  signature_reference e ctx delayed prefix arguments

(* After SHARP is bound, [♯_] is the only constructor that a scope names as
   a global. *)
and is_sharp e id =
  match (Core.global e.core id).definition with
  | Constructor _ -> true
  | _ -> false

and infer_tree e ctx tree =
  Instances.postponing e @@ fun () -> infer_tree_now e ctx tree

and infer_tree_now e ctx tree =
  let token = tree_token e tree in
  let head, arguments = head_of_tree e ctx tree in
  match head with
  | Head_term (Def id, _) when is_sharp e id ->
      unsupported e token "♯ where the type ∞ A is not known yet"
  | Head_term (term, type_) ->
      let ((term, _) as result) =
        apply_arguments e ctx token term type_ arguments
      in
      check_kan_application e ctx token term;
      result
  | Head_constructors (ids, reference) -> (
      let choice =
        match ids with
        | [ id ] -> Some id
        | _ -> constructor_from_arguments e ctx ids arguments
      in
      match choice with
      | Some id ->
          warn_constructor_use e (Written_use reference) ids id;
          let type_, arguments =
            constructor_fields ~check:check_argument e ctx id [] arguments
          in
          apply_arguments e ctx token (Con id) type_ arguments
      | None when e.defer_local_types && arguments <> [] ->
          (* A later use of this local binding may determine its type. *)
          let expected = eval e ctx (fresh_meta e ctx) in
          let term =
            postpone_constructor e ctx token ~use:(Written_use reference) ids
              arguments expected
          in
          (term, expected)
      | None ->
          fail e token
            "ambiguous constructor: its datatype cannot be inferred here")
  | Head_sort universe ->
      sort_application ~check:check_tree e ctx token universe arguments
  | Head_synonym (synonym, reference) ->
      infer_synonym ~apply:apply_arguments ~check:check_argument e ctx tree
        ~reference synonym arguments
  | Head_projections candidates ->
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
    | ({ arg_visibility = Explicit; _ } as principal) :: after ->
        Some (List.rev before, principal, after)
    | argument :: after -> split (argument :: before) after
  in
  let projection chosen =
    match head_of_use e ctx token chosen with
    | Head_term (term, type_) -> (term, type_)
    | _ -> raise (Internal "an overloaded projection names a definition")
  in
  match (split [] arguments, expected) with
  | None, Some expected ->
      let term, type_ =
        projection (projection_for_expected e ctx token candidates expected)
      in
      (term, type_, arguments)
  | None, None ->
      refuse_projection e token "it is not applied to a visible argument"
  | Some (before, principal, after), _ -> (
      if principal.arg_binders <> [] || Option.is_some principal.arg_checker
      then
        refuse_projection e token
          "the type of its principal argument cannot be inferred";
      let principal_token = tree_token e principal.arg_tree in
      let term, type_ = infer_tree e ctx principal.arg_tree in
      let term, type_ = insert_implicit e ctx term type_ in
      let record = principal_record e ctx token type_ in
      let chosen = projection_for_record e token candidates record in
      let fn, domain = projection chosen in
      match
        instance_projection ~check:check_argument e ctx token chosen domain term
          type_ before
      with
      | Some (term, type_) -> (term, type_, after)
      | None ->
          let checked =
            {
              principal with
              arg_checker =
                Some
                  (fun ctx expected ->
                    Sizes.subtype e ctx principal_token type_ expected;
                    term);
            }
          in
          (fn, domain, before @ (checked :: after)))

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
      arg_visibility = Explicit;
      arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ };
      _;
    }
    :: rest
    when Option.is_some (overloaded_field e ctx field) ->
      (* [r .π] with an overloaded [π] is [π r]: the type of [r] chooses. *)
      let term, type_ = insert_implicit e ctx term type_ in
      let candidates = Option.get (overloaded_field e ctx field) in
      let record = principal_record e ctx field.first type_ in
      let chosen = projection_for_record e field.first candidates record in
      warn_entity_use e field.first chosen;
      let term, type_ =
        match chosen with
        | Global { id; _ } when Ids.mem e.session.fields id ->
            postfix_projection e ctx field.first term type_ id
        | chosen -> (
            match head_of_entity ~last:field.last e ctx field.first chosen with
            | Head_term (projection, projection_type) -> (
                match
                  instance_projection ~check:check_argument e ctx field.first
                    chosen projection_type term type_ []
                with
                | Some projected -> projected
                | None ->
                    let record =
                      {
                        arg_visibility = Explicit;
                        arg_name = None;
                        arg_tree = Mixfix.Leaf field;
                        arg_binders = [];
                        arg_checker =
                          Some
                            (fun ctx expected ->
                              unify e ctx field.first type_ expected;
                              term);
                      }
                    in
                    apply_arguments e ctx field.first projection projection_type
                      [ record ])
            | _ ->
                raise (Internal "an overloaded projection names a definition"))
      in
      apply_with_instances e ctx token uses pending term type_ rest
  | {
      arg_visibility = Explicit;
      arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ };
      _;
    }
    :: rest
    when field_of e ctx field <> None ->
      (* [r .π] is the field [π] of [r]. *)
      let term, type_ = insert_implicit e ctx term type_ in
      let projection, entity = Option.get (field_of e ctx field) in
      check_alias_use ~last:field.last e field.first entity;
      warn_named_use e field.first projection;
      let term, type_ =
        postfix_projection e ctx field.first term type_ projection
      in
      apply_with_instances e ctx token uses pending term type_ rest
  | {
      arg_visibility = Explicit;
      arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ };
      _;
    }
    :: rest
    when Option.is_some (copied_field e ctx field) ->
      (* [r .π] supplies the record with the visibility of the copied
         projection. In particular, [open R {{...}}] makes it [π {{r}}]. *)
      let id, prefix = Option.get (copied_field e ctx field) in
      let term, type_ = insert_implicit e ctx term type_ in
      let projection, projection_type = infer e ctx field in
      let record =
        {
          arg_visibility = copied_field_visibility e id prefix;
          arg_name = None;
          arg_tree = Mixfix.Leaf field;
          arg_binders = [];
          arg_checker =
            Some
              (fun ctx expected ->
                unify e ctx field.first type_ expected;
                term);
        }
      in
      let term, type_ =
        apply_arguments e ctx field.first projection projection_type [ record ]
      in
      apply_with_instances e ctx token uses pending term type_ rest
  | argument :: rest -> (
      let argument_token = tree_token e argument.arg_tree in
      match Core.force e.core type_ with
      | VPi (binder, domain, closure) ->
          let matches =
            binder.visibility = argument.arg_visibility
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
              erased_position e binder.erased (fun () ->
                  check_argument e ctx argument domain)
            in
            e.erasing <- e.erasing - 1;
            let erased = App (Def Core.erased, proof) in
            let argument_value =
              if Core.uses_argument uses closure.body then eval e ctx erased
              else VDef (Core.erased, [])
            in
            apply_with_instances e ctx token uses pending
              (App (term, erased))
              (Core.instantiate e.core closure argument_value)
              rest)
          else if matches then
            let value =
              erased_position e binder.erased (fun () ->
                  check_argument e ctx argument domain)
            in
            (* Check the operand first. Its inferred family may now ignore
               the value, even when the written codomain mentions it. *)
            let argument_value =
              if Core.codomain_needs_argument ?uses e.core closure then
                eval e ctx value
              else VDef (Core.erased, [])
            in
            apply_with_instances e ctx token uses pending
              (App (term, value))
              (Core.instantiate e.core closure argument_value)
              rest
          else if binder.visibility = Implicit && binder.irrelevant then (
            Core.set_origin e.core token;
            let evidence =
              irrelevant_meta e ctx token ~erased:binder.erased domain
            in
            apply_with_instances e ctx token uses pending
              (App (term, evidence))
              (Core.instantiate e.core closure (eval e ctx evidence))
              arguments)
          else if binder.visibility = Implicit then (
            Core.set_origin e.core token;
            let meta = omitted_meta e ctx token binder closure domain in
            apply_with_instances e ctx token uses pending
              (App (term, meta))
              (Core.instantiate e.core closure (eval e ctx meta))
              arguments)
          else if binder.visibility = Instance && binder.irrelevant then
            (* The value is erased, but its type can depend on operands that
               come later. Require evidence after checking those operands. *)
            let evidence = Instances.irrelevant_evidence e ctx argument_token in
            let argument = App (Def Core.erased, evidence) in
            apply_with_instances e ctx token uses
              ((argument_token, binder, domain, evidence) :: pending)
              (App (term, argument))
              (Core.instantiate e.core closure (eval e ctx argument))
              arguments
          else if binder.visibility = Instance then
            let term, type_ =
              insert_instance e ctx argument_token term binder domain closure
            in
            apply_with_instances e ctx token uses pending term type_ arguments
          else fail e argument_token "unexpected hidden argument"
      | VFlex (meta, _)
        when argument.arg_visibility = Explicit
             && Options.cubical e.options <> `None
             && List.exists
                  (fun obligation ->
                    Core.tick e.core;
                    obligation.constructor_meta = meta
                    &&
                    match obligation.constructor_operands with
                    | Postponed_lambda _ -> true
                    | _ -> false)
                  e.constructor_obligations
             && settle_constructors e
             && Core.meta_solved e.core meta ->
          (* Later operands may have fixed the domain of a delayed motive.
             Its result can be a path, so inspect the checked motive before
             committing to a Pi for the next argument. *)
          apply_with_instances e ctx token uses pending term type_ arguments
      (* An earlier equation can determine that the result at a
         point is itself a path. Retry it before refining to a Pi. *)
      | VFlex (meta, _)
        when argument.arg_visibility = Explicit
             && Options.cubical e.options <> `None
             && (match Core.spine_view [] term with
                | Def id, _ -> builtin e "PATHAPPLY" = Some id
                | _ -> false)
             && Core.postponed e.core <> []
             &&
             (retry_equations e;
              Core.meta_solved e.core meta) ->
          apply_with_instances e ctx token uses pending term type_ arguments
      | VFlex _ as flexible
        when argument.arg_visibility = Explicit
             || argument.arg_visibility = Implicit
                && argument.arg_name = None && argument.arg_binders = []
                && argument.arg_checker = None
                && match term with Var _ -> true | _ -> false -> (
          (* For [λ f → f {x}], keep the written visibility in the guarded
             equation. Another constraint must still determine the type of
             [f]. Named arguments need the actual telescope for lookup. *)
          let binder =
            { (Core.explicit "_") with visibility = argument.arg_visibility }
          in
          match
            refine_to_function ~guard:true e ctx argument_token binder flexible
          with
          | Some type_ ->
              apply_with_instances e ctx token uses pending term type_ arguments
          | None -> not_a_function e ctx argument_token flexible)
      | other
        when argument.arg_visibility = Explicit
             && argument.arg_name = None
             && path_type e other <> None ->
          (* [p r] for [p : PathP A x y] is [p @ r : A r]. *)
          let level, family, x, y = Option.get (path_type e other) in
          let point = check_argument e ctx argument (interval_type e token) in
          let quoted value = quote e ctx value in
          let term =
            path_application e argument_token
              (quoted level, quoted family, quoted x, quoted y)
              term point
          in
          apply_with_instances e ctx token uses pending term
            (Core.apply e.core family (eval e ctx point))
            rest
      | VBlocked (_, _, blocker)
        when blocker >= 0 && Instances.resolve_blocker e blocker ->
          apply_with_instances e ctx token uses pending term type_ arguments
      | other -> not_a_function e ctx argument_token other)

and not_a_function e ctx token type_ =
  fail e token
    (Printf.sprintf "%s is not a function type, but it is applied"
       (show e ctx type_))

and check_tree ?(as_operand = false) e ctx (tree : Parse.expr Mixfix.tree)
    expected =
  Instances.postponing e @@ fun () ->
  match tree with
  | Mixfix.Apply (Mixfix.Leaf ({ form = Parse.Quote; _ } as keyword), [ tactic ])
    when text e keyword.first = "unquote"
         &&
         match Core.force e.core expected with
         | VPi (binder, _, _) -> binder.visibility = Explicit
         | _ -> true ->
      e.hooks.unquote e ctx keyword.first tactic expected
  (* A macro is checked as [unquote] of its application, against the type
     when it takes no more arguments. *)
  | (Mixfix.Leaf atom | Mixfix.Apply (Mixfix.Leaf atom, _))
    when Option.is_some (macro_entity e ctx atom)
         &&
         match Core.force e.core expected with
         | VPi (binder, _, _) -> binder.visibility = Explicit
         | _ -> true -> (
      let arguments =
        match tree with Mixfix.Apply (_, arguments) -> arguments | _ -> []
      in
      match e.hooks.macro e ctx atom arguments (Some expected) with
      | term, _, [] -> term
      | term, type_, rest ->
          let term, type_ =
            apply_arguments e ctx atom.first term type_
              (List.map (argument_of e) rest)
          in
          check_implicit e ctx atom.first term type_ expected)
  | Mixfix.Leaf atom
    when match atom.form with Parse.Ident -> false | _ -> true ->
      check e ctx atom expected
  | _ -> (
      match Core.force e.core expected with
      | VPi (binder, domain, closure) when binder.visibility <> Explicit -> (
          let term =
            match tree with
            | (Mixfix.Leaf _ | Mixfix.Section_operand _)
              when as_operand
                   && binder.visibility = Implicit
                   && relation_on_hidden_variables e ctx expected -> (
                let head =
                  match tree with
                  | Mixfix.Leaf atom -> head_of_atom e ctx atom
                  | Mixfix.Section_operand (origin, level) ->
                      Some
                        (head_of_local e ctx origin.last
                           (ctx.level - level - 1))
                  | _ -> None
                in
                match head with
                | Some (Head_term (term, type_)) -> (
                    match Core.force e.core type_ with
                    | VPi (given, _, _)
                      when given.visibility = binder.visibility
                           && given.irrelevant = binder.irrelevant ->
                        if Core.try_equate e.core ctx.level type_ expected then
                          Some term
                        else
                          specialize_relation e ctx (tree_token e tree) term
                            type_ expected
                    | _ -> None)
                | _ -> None)
            | _ -> None
          in
          match term with
          | Some term -> term
          | None -> (
              let inner = bind e ctx "" binder domain in
              let body =
                check_tree e inner tree
                  (Core.instantiate e.core closure (VRigid (ctx.level, [])))
              in
              (* A local witness can solve an irrelevant goal when it stays
                 visible under erasure. Contract only after ordinary checking
                 has determined the hidden argument to be this very binder. *)
              match body with
              | App (Var index, argument)
                when e.erasing <> 0 && as_operand
                     && binder.visibility = Implicit
                     && index > 0
                     && (match Core.force e.core (eval e inner argument) with
                        | VRigid (slot, []) -> slot = ctx.level
                        | _ -> false)
                     && Core.convertible e.core ctx.level
                          (List.nth ctx.types (index - 1))
                          expected ->
                  Var (index - 1)
              | _ -> Lam (binder, body)))
      | VPi (left_binder, left_type, left_body)
        when match tree with Mixfix.Section_ends _ -> true | _ -> false -> (
          match tree with
          | Mixfix.Section_ends (name, left, right, arguments) -> (
              let left_name = text e left.last in
              let right_name = text e right.last in
              let left_binder = { left_binder with name = left_name } in
              let left_ctx = bind e ctx "" left_binder left_type in
              let target =
                Core.instantiate e.core left_body (VRigid (ctx.level, []))
              in
              match Core.force e.core target with
              | VPi (right_binder, right_type, right_body)
                when right_binder.visibility = Explicit ->
                  let right_binder = { right_binder with name = right_name } in
                  let inner = bind e left_ctx "" right_binder right_type in
                  let expected =
                    Core.instantiate e.core right_body
                      (VRigid (left_ctx.level, []))
                  in
                  let operands =
                    section_ends_operands ctx.level left right arguments
                  in
                  Lam
                    ( left_binder,
                      Lam
                        ( right_binder,
                          check_tree e inner
                            (Mixfix.Operator (name, left, operands))
                            expected ) )
              | _ ->
                  fail e right.first
                    "this operator section needs a second explicit argument")
          | _ -> raise (Internal "not an operator section"))
      | VPi (binder, domain, closure)
        when match tree with Mixfix.Section_holes _ -> true | _ -> false -> (
          match tree with
          | Mixfix.Section_holes (name, origin, holes, arguments) ->
              let binder = { binder with name = text e origin.last } in
              let inner = bind e ctx "" binder domain in
              Lam
                ( binder,
                  check_tree e inner
                    (section_first_hole ctx.level name origin holes arguments)
                    (Core.instantiate e.core closure (VRigid (ctx.level, [])))
                )
          | _ -> raise (Internal "not a section"))
      | VPi (binder, domain, closure)
        when match tree with Mixfix.Section _ -> true | _ -> false -> (
          (* The expected type gives the type of the missing operand, and
             its result type chooses between overloaded constructors.
             In [f ∘_] a hidden binder in that result must scope over the
             application of the missing operand as well. *)
          match tree with
          | Mixfix.Section (side, name, origin, arguments) ->
              let spelling = text e origin.last in
              let binder = { binder with name = spelling } in
              let inner = bind e ctx "" binder domain in
              Lam
                ( binder,
                  check_tree e inner
                    (Mixfix.Operator
                       ( name,
                         origin,
                         section_operands ctx.level side origin arguments ))
                    (Core.instantiate e.core closure (VRigid (ctx.level, [])))
                )
          | _ -> raise (Internal "not a section"))
      | reduced ->
          let tree = grouped_constructor e ctx tree reduced in
          let token = tree_token e tree in
          let head, arguments = head_of_tree e ctx tree in
          let expected =
            match head with
            | Head_term _ -> comparison_family e expected reduced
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
  | ( Def id,
      ({
         arg_visibility = Explicit;
         arg_name = None;
         arg_checker = None;
         arg_binders = [];
         arg_tree = Mixfix.Leaf { form = Parse.Paren expr; _ };
       } as operand)
      :: rest )
    when Options.cubical e.options <> `None
         && (not
               (Options.erasure e.options || Sizes.active e
               || Core.rewriting_active e.core))
         && e.core.operand_capture = None
         && e.generalizing = None
         && (builtin e "EQUIVFUN" = Some id || inverse_section e ctx type_) -> (
      let tree = tree_of e ctx expr in
      let prepare origin head ty prefix last captured =
        let fn, ty = apply_arguments e ctx origin head ty prefix in
        match Core.force e.core ty with
        | VPi
            ( { visibility = Explicit; irrelevant = false; erased = false; _ },
              domain,
              ({ body = App (App (App (App (Def eq, l), r), a), b); _ } as
               closure) )
          when builtin e "EQUIV" = Some eq ->
            let arg = check_argument e ctx last domain in
            let app = App (fn, arg) in
            let value = eval e ctx arg in
            let actual = Core.instantiate e.core closure value in
            check_kan_application e ctx origin app;
            let raw =
              match captured with
              | Some vars -> arg :: vars
              | None -> List.rev (snd (Core.spine_view [] app))
            in
            let term, type_, witness =
              match
                supply_carriers e ctx term type_ raw (value :: closure.env) eq
                  (builtin e "EQUIVFUN" <> Some id)
                  [ l; r; a; b ]
              with
              | Some (applied, ty) -> (applied, ty, Some (arg, value, domain))
              | None -> (term, type_, None)
            in
            let check ctx expected =
              check_implicit e ctx origin app actual expected
            in
            #( term,
               type_,
               { operand with arg_checker = Some check } :: rest,
               witness )
        | _ -> ordinary ()
      in
      match tree with
      | Mixfix.Apply
          ( Mixfix.Leaf ({ form = Parse.Ident; first; last } as atom),
            (([ _ ] | [ _; _ ]) as args) )
        when first = last && Option.is_none (macro_entity e ctx atom) -> (
          let written = List.map (argument_of e) args in
          if not (List.for_all explicit_operand written) then ordinary ()
          else
            let index = lookup ctx (text e first) in
            match (index, written) with
            | -1, [ x; y ] -> (
                match find_entity e atom with
                | Some (Global { id; prefix = 0; _ })
                  when equivalence_result e (Core.global e.core id).type_value
                  -> (
                    match head_of_atom e ctx atom with
                    | Some (Head_term ((Def found as head), ty)) when found = id
                      ->
                        prepare first head ty [ x ] y None
                    | _ -> ordinary ())
                | _ -> ordinary ())
            | i, [ x ] when i >= 0 -> (
                match List.nth ctx.types i with
                | VPi
                    ( {
                        visibility = Explicit;
                        irrelevant = false;
                        erased = false;
                        _;
                      },
                      _,
                      { body; env } ) as ty
                  when List.compare_length_with env 32 <= 0
                       && carrier_template e (List.length env + 1) body -> (
                    match rigid_substitution ctx env with
                    | Some vars ->
                        relevant_use e ctx first i;
                        prepare first (Var i) ty [] x (Some vars)
                    | None -> ordinary ())
                | _ -> ordinary ())
            | _ -> ordinary ())
      | _ -> ordinary ())
  | _ -> ordinary ()

(* Check a projected proof once. If the middle object is unavailable,
   keep the proof and let ordinary implicit insertion handle the call. *)
and prepare_first e ctx relation width first =
  let miss () = (first, None) in
  match first.arg_tree with
  | Mixfix.Leaf { form = Parse.Paren expr; _ } -> (
      match global_application e ctx expr with
      | Some
          ( atom,
            id,
            ([
               _; _; { arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ }; _ };
             ] as args) )
        when (match (field_of e ctx field, builtin e "SIGMA") with
             | Some (projection, _), Some sigma ->
                 Ids.find_opt e.session.fields projection = Some (sigma, 1)
             | _ -> false)
             && (builtin e "EQUIVFUN" = Some id
                || inverse_section e ctx (Core.global e.core id).type_value)
        -> (
          match head_of_atom e ctx atom with
          | Some (Head_term ((Def found as head), ty)) when found = id -> (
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
                    check_implicit e ctx token term ty expected
                  in
                  ({ first with arg_checker = Some check }, hint)
              | _ -> miss ())
          | _ -> miss ())
      | _ -> miss ())
  | _ -> miss ()

and with_composition e ctx term arguments =
  match arguments with
  | [
   proof; ({ arg_tree = Mixfix.Leaf { form = Parse.Paren expr; _ }; _ } as arg);
  ]
    when explicit_operand arg -> (
      match endpoints e term with
      | None -> arguments
      | Some (relation, width, params) -> (
          match global_application e ctx expr with
          | Some (atom, id, [ p; q ])
            when composition_signature relation width
                   (Core.global e.core id).type_ ->
              let check actual expected =
                let ordinary () =
                  check_written_argument e actual arg expected
                in
                if actual != ctx then ordinary ()
                else
                  match head_of_atom e ctx atom with
                  | Some (Head_term ((Def found as fn), ty)) when found = id ->
                      let p, middle = prepare_first e ctx relation width p in
                      let supplied =
                        Option.bind middle
                          (apply_objects e ctx fn ty relation width params)
                      in
                      let fn, ty = Option.value supplied ~default:(fn, ty) in
                      let result =
                        check_application ~check:check_argument
                          ~apply:apply_arguments e ctx atom.first fn ty [ p; q ]
                          expected
                      in
                      check_kan_application e ctx atom.first result;
                      result
                  | _ -> ordinary ()
              in
              [ proof; { arg with arg_checker = Some check } ]
          | _ -> arguments))
  | _ -> arguments

and check_application_head e ctx tree token head arguments expected =
  match head with
  | Head_term (Def id, _) when is_sharp e id -> (
      match arguments with
      | [ ({ arg_visibility = Explicit; arg_name = None; _ } as argument) ] ->
          delay e ctx token argument expected
      | _ -> unsupported e token "♯ without exactly one explicit argument")
  | Head_constructors (ids, reference) ->
      check_constructor ~apply:apply_arguments ~check:check_argument e ctx token
        ~use:(Written_use reference) ids arguments expected
  | Head_term (term, type_) ->
      (* [inS] returns a subtype whose partial element depends on the
         argument. Its carrier is already known from an expected [Sub].
         In particular a lambda at a path carrier must bind an interval
         and check the endpoints, even before the face is compared. *)
      let term, type_ =
        match (term, arguments, expected) with
        | ( Def id,
            [
              { arg_visibility = Explicit; _ }; { arg_visibility = Explicit; _ };
            ],
            VDef (data, _) )
          when Options.cubical e.options <> `None
               && builtin e "primHComp" = Some id
               && Option.is_some (datatype_of e data) -> (
            (* Check the sides of a saturated homogeneous composition at
               the known result carrier. In a dependent pair its first
               component can then determine a Glue type for the second
               component before the face variables go out of scope. *)
            match Option.map (Core.force e.core) (type_of e ctx expected) with
            | Some (VSort (VUniverse level)) ->
                List.fold_left
                  (fun (term, type_) value ->
                    (App (term, quote e ctx value), instantiate_pi e type_ value))
                  (term, type_) [ level; expected ]
            | _ -> (term, type_))
        | ( Def id,
            [
              { arg_visibility = Explicit; arg_tree = side; _ };
              { arg_visibility = Explicit; _ };
            ],
            VDef
              ( glue,
                [
                  EApp equiv;
                  EApp family;
                  EApp face;
                  EApp base;
                  EApp lt;
                  EApp la;
                ] ) )
          when Options.cubical e.options <> `None
               && builtin e "prim^glue" = Some id
               && (match side with
                  | Mixfix.Leaf expr -> not (unannotated_lambda expr)
                  | _ -> true)
               &&
               match (Core.global e.core glue).definition with
               | Primitive (Kan (Glue_type _, _)) -> true
               | _ -> false ->
            (* A system or a typed side can determine its extent. A plain
               lambda may leave the face unsolved and needs ordinary
               inference, even with a known result type. *)
            List.fold_left
              (fun (term, type_) value ->
                (App (term, quote e ctx value), instantiate_pi e type_ value))
              (term, type_)
              [ la; lt; base; face; family; equiv ]
        | ( Def id,
            [ { arg_visibility = Explicit; _ } ],
            VDef (sub, [ _; EApp face; EApp carrier; EApp level ]) )
          when Options.cubical e.options <> `None
               && builtin e "SUBIN" = Some id
               && builtin e "SUB" = Some sub
               && Option.is_some (path_type e carrier) ->
            List.fold_left
              (fun (term, type_) value ->
                (App (term, quote e ctx value), instantiate_pi e type_ value))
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
        check_application ~check:check_argument ~apply:apply_arguments e ctx
          token term type_ arguments expected
      in
      check_kan_application e ctx token term;
      term
  | Head_projections candidates ->
      let term, type_, arguments =
        projection_head e ctx token candidates arguments (Some expected)
      in
      check_application ~check:check_argument ~apply:apply_arguments e ctx token
        term type_ arguments expected
  | Head_sort universe ->
      let term, type_ =
        sort_application ~check:check_tree e ctx token universe arguments
      in
      unify e ctx token type_ expected;
      term
  | Head_synonym (synonym, reference) ->
      check_synonym ~apply:apply_arguments ~check:check_argument ~path_boundary
        e ctx tree ~reference synonym arguments expected

and record_expression e ctx (expr : Parse.expr) fields modules expected =
  match expected with
  | VFlex _ -> (
      match records_with_fields e fields with
      | _ :: _ :: _ -> postpone_record e ctx expr expected
      | candidates ->
          let inferred = record_candidate e ctx expr candidates in
          let term = construct_record e ctx expr fields modules inferred in
          Sizes.subtype e ctx expr.first inferred expected;
          term)
  | _ -> construct_record e ctx expr fields modules expected

and infer_record_expression e ctx (expr : Parse.expr) fields modules =
  match records_with_fields e fields with
  | _ :: _ :: _ ->
      let type_ = eval e ctx (fresh_meta e ctx) in
      (postpone_record e ctx expr type_, type_)
  | candidates ->
      let type_ = record_candidate e ctx expr candidates in
      (construct_record e ctx expr fields modules type_, type_)

and record_candidate e ctx (expr : Parse.expr) = function
  | [ found ] -> infer_record_type e ctx expr.first found
  | _ -> fail e expr.first "no record in scope has the written fields"

and postpone_record e ctx (expr : Parse.expr) expected =
  Core.set_origin e.core expr.first;
  let constructor_meta = Core.meta_count e.core in
  let term = typed_meta e ctx expr.first expected in
  e.constructor_obligations <-
    {
      constructor_ctx = ctx;
      constructor_meta;
      constructor_placeholder = eval e ctx term;
      constructor_type = expected;
      constructor_token = expr.first;
      constructor_candidates = [];
      constructor_operands =
        Postponed_record
          {
            record = expr;
            record_scope = e.scope;
            record_fixities = e.fixities;
            record_notations = e.field_notations;
            record_erasing = e.erasing;
          };
    }
    :: e.constructor_obligations;
  term

and check_record_update e ctx (expr : Parse.expr) original fields expected =
  match expected with
  | VFlex _ | VBlocked _ ->
      let term, inferred = infer_record_update e ctx expr original fields in
      Sizes.subtype e ctx expr.first inferred expected;
      term
  | _ ->
      let original = check e ctx original expected in
      update_record e ctx expr fields original expected

and infer_record_update e ctx expr original fields =
  let term, type_ = infer e ctx original in
  let term, type_ = insert_implicit e ctx term type_ in
  (update_record e ctx expr fields term type_, type_)

and update_record e ctx (expr : Parse.expr) fields original type_ =
  let construct ctx slot =
    let inherit_field projection expected =
      let head ctx =
        let record = Var (ctx.level - 1 - slot) in
        let term, type_ =
          postfix_projection e ctx expr.first record type_ projection
        in
        Head_term (term, type_)
      in
      check_record_operand e ctx expr.first head expected
    in
    check_record ~inherit_field ~check ~check_member:check_record_member e ctx
      expr fields [] type_
  in
  match original with
  | Var index -> construct ctx (ctx.level - 1 - index)
  | _ ->
      (* Bind the original once and make the let visible to term checking
         and termination through a typed auxiliary. *)
      let inner =
        define e ctx "" (Core.explicit "") type_ (eval e ctx original)
      in
      let body = construct inner ctx.level in
      e.auxiliaries <- e.auxiliaries + 1;
      let name = Printf.sprintf "update-%d" e.auxiliaries in
      let id = add_function e ctx name (quote e ctx type_) in
      let rec bind_prefix count tree =
        if count = 0 then tree else bind_prefix (count - 1) (Bind tree)
      in
      install e id (bind_prefix ctx.level (Bound (original, Body body)));
      e.group <- (id, expr.first) :: e.group;
      (match e.generalizing with
      | Some generalizing -> capture_reference generalizing id
      | None -> ());
      fst (global_reference e ctx id ctx.level)

and construct_record e ctx expr fields modules type_ =
  let modules = List.map (record_module e ctx) modules in
  check_record ~check ~check_member:check_record_member e ctx expr fields
    modules type_

and record_module e ctx (entry : Parse.module_assignment) =
  let name = entry.module_name in
  let token = name.first in
  match opened_module e name with
  | Some contents ->
      let filtered = Imports.apply_directive e token contents entry.directive in
      (* The target fields can constrain both the module arguments and local
         definitions in them, including the clauses of a copattern lambda.
         The enclosing declaration checks any obligations left over. *)
      let defer = e.defer_local_types in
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
      fail e token ("no module " ^ Parse.name_text e.tokens name ^ " in scope")

and check_record_member e ctx token member expected =
  check_record_operand e ctx token
    (fun ctx -> head_of_entity e ctx token member)
    expected

and check_record_operand e ctx token head expected =
  match Core.force e.core expected with
  | VPi (binder, domain, closure) when binder.visibility <> Explicit ->
      let inner = bind e ctx "" binder domain in
      let result = Core.instantiate e.core closure (VRigid (ctx.level, [])) in
      Lam (binder, check_record_operand e inner token head result)
  | expected ->
      let origin =
        Mixfix.Leaf { Parse.first = token; last = token; form = Ident }
      in
      check_application_head e ctx origin token (head ctx) [] expected

(* Check a postponed lambda once its domain is known, or, with [force],
   as it stands. *)
let rec resolve_lambda ~force e obligation =
  match obligation.constructor_operands with
  | Postponed_lambda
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
        (e.scope, e.fixities, e.field_notations, e.erasing, e.compile_time)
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
                waits_for_empty_domain e ctx (visibility_of visibility)
                  obligation.constructor_type
            | Parse.Lambda _
              when waits_for_instance e obligation.constructor_type ->
                true
            | Parse.Lambda ({ pattern = Some _; _ } :: _, _) ->
                waits_for_telescope e ctx obligation.constructor_type
            | Parse.Lambda _ when Options.cubical e.options <> `None ->
                waits_for_lambda_domain e ctx lambda obligation.constructor_type
            | _ -> waits_for_domain e ctx clauses obligation.constructor_type)
           || (system || needs_carrier)
              &&
              match Core.force e.core obligation.constructor_type with
              | VFlex _ -> true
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
                    check_lambda e ctx lambda.first (lambda_names e bindings)
                      body obligation.constructor_type
                | _ ->
                    e.hooks.extended_lambda e ctx lambda
                      obligation.constructor_type)
        in
        Core.set_origin e.core obligation.constructor_token;
        match
          Core.equate e.core ctx.level obligation.constructor_placeholder
            (eval e ctx term)
        with
        | () -> true
        | exception Mismatch ->
            fail e obligation.constructor_token
              "lambda conflicts with the expected result")
  | _ -> false

and resolve_constructor e obligation =
  match obligation.constructor_operands with
  | Postponed_lambda _ -> resolve_lambda ~force:false e obligation
  | Postponed_record record -> resolve_record e obligation record
  | Bare_constructor _ | Written_constructor _ ->
      resolve_written_constructor e obligation

(* Check a postponed record expression once its type is a record. *)
and resolve_record e obligation
    ({ record; record_scope; record_fixities; record_notations; record_erasing } :
      postponed_record) =
  let ctx = obligation.constructor_ctx in
  match Core.force e.core obligation.constructor_type with
  | VFlex _ | VBlocked _ -> false
  | expected -> (
      let fields, modules =
        match record.form with
        | Parse.Record_expr fields -> (fields, [])
        | Parse.Record_from_modules (fields, modules) -> (fields, modules)
        | _ -> raise (Internal "postponed record")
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
        Core.equate e.core ctx.level obligation.constructor_placeholder
          (eval e ctx term)
      with
      | () -> true
      | exception Mismatch -> raise (Internal "postponed record"))

and resolve_written_constructor e obligation =
  let ctx = obligation.constructor_ctx in
  let token = obligation.constructor_token in
  match constructor_result_head e ctx.level obligation.constructor_type with
  | None -> false
  | Some _ -> (
      let check use arguments =
        check_constructor ~apply:apply_arguments ~check:check_argument e ctx
          token ~use obligation.constructor_candidates arguments
          obligation.constructor_type
      in
      let term =
        match obligation.constructor_operands with
        | Postponed_lambda _ | Postponed_record _ ->
            raise (Internal "postponed lambda or record")
        | Bare_constructor use -> check use []
        | Written_constructor
            {
              use;
              operands;
              operand_scope;
              operand_fixities;
              operand_notations;
              operand_erasing;
              operand_compile_time;
            } ->
            let arguments =
              List.map
                (fun operand ->
                  {
                    arg_visibility = operand.constructor_visibility;
                    arg_name = operand.constructor_name;
                    arg_tree = operand.constructor_tree;
                    arg_binders = operand.constructor_binders;
                    arg_checker = None;
                  })
                operands
            in
            let scope, fixities, notations, erasing, compile_time =
              (e.scope, e.fixities, e.field_notations, e.erasing, e.compile_time)
            in
            e.scope <- operand_scope;
            e.fixities <- operand_fixities;
            e.field_notations <- operand_notations;
            e.erasing <- operand_erasing;
            e.compile_time <- operand_compile_time;
            Fun.protect
              (fun () -> check use arguments)
              ~finally:(fun () ->
                e.scope <- scope;
                e.fixities <- fixities;
                e.field_notations <- notations;
                e.erasing <- erasing;
                e.compile_time <- compile_time)
      in
      Core.set_origin e.core token;
      match
        Core.equate e.core ctx.level obligation.constructor_placeholder
          (eval e ctx term)
      with
      | () -> true
      | exception Mismatch ->
          fail e token "constructor conflicts with the expected result")

let force_lambda e obligation = ignore (resolve_lambda ~force:true e obligation)
