(* A branch or scrutinee can use enclosing evidence directly or inside calls.
   Keep the implicit context of every enclosing callee in its original
   slots. Pattern aliases such as a pair's second field can also be used. *)
let enclosing_arguments e (ctx : Context.t) prefix expr found =
  let rec visit lower (expr : Parse.expr) found =
    Term.tick e.Session.core;
    match expr.form with
    | Parse.Paren inner -> visit lower inner found
    | Parse.Ident when expr.first = expr.last ->
        let name = Session.text e expr.first in
        let index = Context.lookup ctx name in
        let slot = ctx.level - 1 - index in
        if index >= 0 && slot >= lower && slot < prefix then
          (slot, name) :: found
        else found
    | Parse.Raw_app ({ form = Ident; first; last } :: args) when first = last
      -> (
        let name = Session.text e first in
        match Scope.find e.scope name with
        | Some { entity = Session.Global { prefix = used; _ }; _ }
          when used < prefix && Context.lookup ctx name < 0 ->
            List.fold_left
              (fun acc arg -> visit (max lower used) arg acc)
              found args
        | _ -> found)
    | _ -> found
  in
  visit 0 expr found

(* A clause that has not matched any argument yet. *)
let unmatched_row rhs : Session.row =
  {
    rhs;
    active = [];
    bindings = [];
    dots = [];
    inexact = false;
    erased_pattern = false;
    rest = [];
    trailing = Session.As_written;
  }

(* A body that only returns an accessible variable of the enclosing scope. *)
let rec returned_capture e (p : Session.problem) (ctx : Context.t)
    (expr : Parse.expr) =
  match expr.form with
  | Parse.Paren inner ->
      Term.tick e.Session.core;
      returned_capture e p ctx inner
  | Parse.Ident when expr.first = expr.last ->
      let name = Session.text e expr.first in
      let index = Context.lookup ctx name in
      let slot = ctx.level - 1 - index in
      if index >= 0 && slot < p.flexible && Context.slot_bound ctx slot then
        Some (slot, name)
      else None
  | _ -> None

(* A field lambda can pass enclosing evidence to a global
   function after the rewrite. Keep its binders local. *)
let field_captures e (p : Session.problem) ctx (field : Parse.expr) =
  match field.form with
  | Parse.Lambda (bindings, body)
    when List.for_all
           (fun (binding : Parse.binding) ->
             binding.pattern = None && binding.local = None)
           bindings ->
      let bind names token =
        Term.tick e.Session.core;
        Scope.Names.add (Session.text e token) () names
      in
      let bound =
        List.fold_left
          (fun names (binding : Parse.binding) ->
            List.fold_left bind names binding.names)
          (Scope.no_names ()) bindings
      in
      List.filter
        (fun (_, name) -> not (Scope.Names.mem name bound))
        (enclosing_arguments e ctx p.flexible body [])
  | _ -> []

(* A global callee cannot consume the old enclosing context
   through hidden section arguments. A sibling definition can,
   so keep its captures in their original positions. *)
let argument_captures e p ctx (expr : Parse.expr) =
  match expr.form with
  | Parse.Record_expr fields ->
      List.fold_left
        (fun found (_, field) ->
          Term.tick e.Session.core;
          List.rev_append (field_captures e p ctx field) found)
        [] fields
  | Parse.Raw_app ({ form = Ident; first; last } :: arguments) when first = last
    -> (
      let name = Session.text e first in
      match Scope.find e.scope name with
      | Some { entity = Session.Global { prefix = 0; _ }; _ }
        when Context.lookup ctx name < 0 ->
          List.filter_map (returned_capture e p ctx) arguments
      | _ -> [])
  | _ -> []

(* The enclosing variable that the clause returns, if it can be captured
   alone, and the enclosing arguments to transport along the equation. *)
let rewrite_captures e (p : Session.problem) ctx (rhs : Session.rhs) =
  let node = rhs.node in
  let capture, arguments =
    match (rhs.rewrites, node.withs, node.using_, node.where_, node.body) with
    | _, (_ :: _ as items), [], None, None when p.flexible > 0 ->
        let arguments =
          List.fold_left
            (fun found (item : Parse.with_expr) ->
              match item.expression.form with
              | Parse.Raw_app _ when item.inversion = None ->
                  enclosing_arguments e ctx p.flexible item.expression found
              | _ -> found)
            [] items
        in
        (None, arguments)
    | _, [], [], None, Some ({ form = Parse.Raw_app _; _ } as expr)
      when p.flexible > 0 ->
        (None, enclosing_arguments e ctx p.flexible expr [])
    | _ :: _, [], [], None, Some expr ->
        (* A returned variable can depend on every endpoint in a
           chain. Transport it alongside later equation arguments. *)
        (None, Option.to_list (returned_capture e p ctx expr))
    | [], [], [], None, Some expr -> (
        match returned_capture e p ctx expr with
        | Some _ as found -> (found, [])
        | None -> (None, argument_captures e p ctx expr))
    | [], [], [], Some (Parse.Local_where declarations), Some expr
      when List.for_all
             (function
               | { Parse.decl = Open { arguments = []; _ }; _ } -> true
               | _ -> false)
             declarations ->
        (None, argument_captures e p ctx expr)
    | _ -> (None, [])
  in
  (* A later equation can consume a proof indexed by more than
     one earlier endpoint. Start transporting it at the first
     rewrite that changes its type. *)
  let arguments =
    if p.flexible = 0 then arguments
    else
      List.fold_left
        (fun found next -> enclosing_arguments e ctx p.flexible next found)
        arguments rhs.rewrites
  in
  (capture, arguments)

(* The clause of the auxiliary function, which matches the proof on [refl]. *)
let rewrite_row e (p : Session.problem) (ctx : Context.t) token rhs ~proof_slot
    of_parent =
  let refl =
    match Session.builtin e "REFL" with
    | Some refl -> refl
    | None -> raise (Term.Internal "REFL builtin")
  in
  let bindings = ref [] in
  List.iteri
    (fun index name ->
      let level = ctx.level - 1 - index in
      if level >= p.flexible && name <> "" then
        bindings :=
          { Session.name; slot = of_parent.(level); token } :: !bindings)
    ctx.names;
  {
    (unmatched_row rhs) with
    active = [ (Session.P_con ([ refl ], [], token), proof_slot) ];
    bindings = !bindings;
  }

let rewrite e (p : Session.problem) ctx (equation : Parse.expr)
    (rhs : Session.rhs) =
  let token = equation.first in
  let equality = Abstraction.equality_type e token in
  let term, type_ = Expression.infer e ctx equation in
  let term, type_ = Heads.insert_implicit e ctx term type_ in
  Metas.settle e;
  (* An overloaded constructor can still hide an occurrence in a rewrite
     endpoint even without a postponed equation. As for a with-expression,
     retry before abstraction and leave final checks to the declaration. *)
  if Term.postponed e.Session.core <> [] || e.constructor_obligations <> [] then
    Metas.settle_pending ~defer:true e;
  let level, carrier, left, right =
    match Eval.force e.core type_ with
    | Term.VDef (id, spine) when id = equality -> (
        let spine = Session.arguments_of_spine e spine in
        match spine with
        | [ carrier; left; right ]
          when (Term.datatype_info e.core equality).parameters = 2 ->
            (Term.zero_level, carrier, left, right)
        | [ level; carrier; left; right ] -> (level, carrier, left, right)
        | _ -> raise (Term.Internal "equality arguments"))
    | other ->
        Session.fail e token
          ("rewrite needs a proof of an equation, but this has type "
         ^ Session.show e ctx other)
  in
  let size = ctx.Context.level in
  let reflexive = Unify.convertible e.core size left right in
  let item =
    if reflexive then
      (* A reflexive rewrite matches the proof directly, so it still
         requires K if the equality cannot be eliminated without it. *)
      {
        Abstraction.item_binder = Term.explicit "w";
        item_term = term;
        item_value = Session.eval e ctx term;
        item_type = type_;
        item_equation = Abstraction.Plain;
      }
    else
      {
        Abstraction.item_binder = Term.explicit "w";
        item_term = Eval.quote e.core size left;
        item_value = left;
        item_type = carrier;
        item_equation =
          Abstraction.Rewrite_equation
            (term, Eval.quote e.core size level, Eval.quote e.core size right);
      }
  in
  let capture, arguments =
    if reflexive then (None, []) else rewrite_captures e p ctx rhs
  in
  let retain_records, captures =
    Abstraction.rewrite_records e p ctx rhs token ~reflexive
  in
  Abstraction.abstract ~retain_records ~captures
    ~inline_count:(if reflexive then 1 else 0)
    ?capture ~arguments e p ctx token [ item ]
    (fun of_parent _ equation_slots value_slots _ ->
      let proof_slot =
        if reflexive then value_slots.(0) else equation_slots.(0)
      in
      [ rewrite_row e p ctx token rhs ~proof_slot of_parent ])

let infer_with_expression e ctx expr =
  let term, type_ = Expression.infer ~defer_constructor:true e ctx expr in
  let core = e.Session.core in
  let rec returns_datatype level = function
    | Term.VPi (binder, _, closure) when binder.visibility <> Term.Explicit ->
        Term.tick core;
        returns_datatype (level + 1)
          (Eval.force core
             (Eval.instantiate core closure (Term.VRigid (level, []))))
    | Term.VDef (id, _) -> Option.is_some (Session.datatype_of e id)
    | _ -> false
  in
  match Eval.force core type_ with
  | Term.VPi (binder, _, _) as hidden when binder.visibility <> Term.Explicit ->
      (* Agda's inferExprForWith inserts hidden arguments only for an
         eventual data or record result. A branch can use a function
         scrutinee at several different hidden arguments. *)
      if returns_datatype ctx.Context.level hidden then
        Heads.insert_implicit e ctx term hidden
      else (term, type_)
  | reduced -> (term, reduced)

let with_item e (ctx : Session.ctx) ~prefix (with_ : Parse.with_expr) =
  let visibility, irrelevant, expr = Patterns.with_argument with_.expression in
  if
    (irrelevant || visibility <> Term.Explicit)
    && (with_.binder <> None || with_.inversion <> None)
  then
    Session.unsupported e expr.first
      "a hidden or irrelevant with-equation or inversion";
  let term, type_ =
    let infer () = infer_with_expression e ctx expr in
    if not irrelevant then infer ()
    else
      let outer = e.Session.erasing in
      e.erasing <- outer + 1;
      Fun.protect ~finally:(fun () -> e.erasing <- outer) infer
  in
  Metas.settle e;
  (* As for rewrite, settle blocked implicit arguments before the
     abstraction compares this scrutinee with occurrences in later
     types. An overloaded constructor can hide that occurrence even
     when there are no postponed equations. Fresh goals are still
     checked at the declaration boundary. *)
  if Term.postponed e.core <> [] || e.constructor_obligations <> [] then
    Metas.settle_pending ~defer:true e;
  let equation =
    match with_.binder with
    | None -> Abstraction.Plain
    | Some binder -> (
        let equality = Abstraction.equality_type e binder in
        match Option.map (Eval.force e.core) (Session.type_of e ctx type_) with
        | Some (Term.VSort (Term.VUniverse level)) ->
            if
              (Term.datatype_info e.core equality).parameters = 2
              && not (Unify.convertible e.core ctx.level level Term.zero_level)
            then
              Session.fail e expr.first
                "this equality requires a carrier in Set";
            Abstraction.Bound_equation
              (binder, Eval.quote e.core ctx.level level)
        | _ ->
            Session.fail e expr.first
              "cannot determine the universe of this with-expression")
  in
  let value = Session.eval e ctx term in
  (if prefix <> 0 then
     match Eval.force e.core value with
     | Term.VRigid (slot, []) when slot < prefix ->
         Session.fail e expr.first
           "cannot with on a variable bound outside this definition"
     | _ -> ());
  {
    Abstraction.item_binder =
      { (Term.explicit "w") with visibility; irrelevant };
    item_term = term;
    item_value = value;
    item_type = type_;
    item_equation = equation;
  }

let rec inline_names e names pattern =
  Term.tick e.Session.core;
  match pattern with
  | Session.P_var (name, token) -> (name, token) :: names
  | Session.P_as (name, token, pattern) ->
      inline_names e ((name, token) :: names) pattern
  | Session.P_con (_, arguments, _) | Session.P_forced (_, arguments, _) ->
      List.fold_left
        (fun names argument -> inline_names e names argument.Session.pattern)
        names arguments
  | Session.P_wild | Session.P_literal _ | Session.P_dot _ | Session.P_absurd _
    ->
      names

(* The scrutinees share the parent scope. Each inversion binds its own
   pattern variables, with later bindings taking precedence in the body.
   Keep every split and dot check even when its name is shadowed. *)
let scope_inversions e patterns =
  let module Names = Session.Spellings in
  let later = ref (Names.of_list []) in
  let scope pattern =
    let seen = ref (Names.of_list []) in
    let visible name token =
      if Names.mem name !seen then
        Session.fail e token ("repeated pattern variable: " ^ name);
      seen := Names.add name !seen;
      not (Names.mem name !later)
    in
    let rec visit pattern =
      Term.tick e.Session.core;
      match pattern with
      | Session.P_var (name, token) ->
          if visible name token then pattern else Session.P_wild
      | Session.P_as (name, token, inner) ->
          if visible name token then Session.P_as (name, token, visit inner)
          else visit inner
      | Session.P_con (ids, args, token) ->
          Session.P_con (ids, List.map argument args, token)
      | Session.P_forced (ids, args, token) ->
          Session.P_forced (ids, List.map argument args, token)
      | Session.P_wild | Session.P_literal _ | Session.P_dot _
      | Session.P_absurd _ ->
          pattern
    and argument (arg : Session.arg_pattern) =
      { arg with pattern = visit arg.pattern }
    in
    let pattern = visit pattern in
    later := Names.union !seen !later;
    pattern
  in
  match patterns with
  | [] | [ _ ] -> patterns
  | _ -> List.rev_map scope (List.rev patterns)

let closed_head core value =
  match Eval.force core value with Term.VDef (_, []) -> true | _ -> false

let visible (binder : Term.binder) =
  binder.visibility = Term.Explicit && not (binder.erased || binder.irrelevant)

let tag_pattern id child =
  let ordinary (arg : Session.arg_pattern) =
    arg.visibility = Term.Explicit && arg.argument = None
  in
  match child.Session.with_patterns with
  | [ Session.P_con ([ head ], [ first; second ], _) ]
    when head = id && child.children = [] && ordinary first && ordinary second
    -> (
      match (first.pattern, second.pattern) with
      | (Session.P_con (_, [], _) as pattern), Session.P_wild -> Some pattern
      | _ -> None)
  | _ -> None

(* SIGMA checks the type of the record and its arity. Inspect the
   constructor telescope for the actual field types and modalities. *)
let project_first e pair id args fst =
  let core = e.Session.core in
  let fields =
    List.fold_left (Session.instantiate_pi e)
      (Term.global core id).Term.type_value
      (Session.arguments_of_spine e args)
  in
  match
    (Eval.force core pair.Abstraction.item_value, Eval.force core fields)
  with
  | Term.VCon (ctor, [ _; _ ]), Term.VPi (binder, carrier, body)
    when ctor = id && visible binder && closed_head core carrier -> (
      let value = Eval.project core pair.item_value 0 fst in
      match Eval.force core (Eval.instantiate core body value) with
      | Term.VPi (second, _, _) when visible second ->
          let term = Term.Proj (pair.item_term, 0, fst) in
          Some
            {
              pair with
              item_term = term;
              item_value = value;
              item_type = carrier;
            }
      | _ -> None)
  | _ -> None

(* For [with pack b] followed by [true , _] and [false , _],
   the generated function need only split on the tag. Otherwise a
   later [with b] can change the witness but leave its type indexed
   by the original b. Only project an evaluated eta pair after checking
   the whole scrutinee. Require closed context and result types so no
   other part of the telescope changes when we abstract the tag. *)
let project_tag e (p : Session.problem) ctx children items =
  let unchanged = (items, fun child -> child.Session.with_patterns) in
  let closed = closed_head e.Session.core in
  match items with
  | [ pair ]
    when pair.Abstraction.item_equation = Abstraction.Plain
         && visible pair.item_binder && p.boundaries = [] && children <> []
         && Options.cubical e.options <> `None -> (
      match Eval.force e.core pair.item_type with
      | Term.VDef (sigma, ([ _; _; _; _ ] as args))
        when Session.builtin e "SIGMA" = Some sigma -> (
          let data = Term.datatype_info e.core sigma in
          match (data.constructors, data.projections) with
          | [| id |], [| fst; _ |]
            when data.eta && data.record && data.defined
                 && List.for_all
                      (fun child -> Option.is_some (tag_pattern id child))
                      children
                 && closed p.target
                 && List.for_all closed ctx.Context.types -> (
              match project_first e pair id args fst with
              | Some item ->
                  ([ item ], fun child -> [ Option.get (tag_pattern id child) ])
              | None -> unchanged)
          | _ -> unchanged)
      | _ -> unchanged)
  | _ -> unchanged

let with_arguments e ctx prefix children =
  (* Each branch can use a different enclosing proof at the refined
     type. Abstraction keeps only slots whose types mention the scrutinee. *)
  if prefix = 0 then []
  else
    List.fold_left
      (fun found (child : Session.node) ->
        Term.tick e.Session.core;
        match (child.body, child.where_) with
        | Some expr, None -> enclosing_arguments e ctx prefix expr found
        | _ -> found)
      [] children

(* The leading inversions that share one group, with their patterns. *)
let inversion_group e ctx (first : Parse.with_expr) written rest =
  let rec group items patterns = function
    | ({ Parse.inversion = Some (written, _); starts_group = false; _ } as item)
      :: rest ->
        group (item :: items)
          (Patterns.pattern_of e ctx written :: patterns)
          rest
    | rest ->
        let rewrites = (List.hd items).Parse.rewrites_after in
        (List.rev items, List.rev patterns, rest, rewrites)
  in
  group [ first ] [ Patterns.pattern_of e ctx written ] rest

(* [with p ← e]: match each value in place and continue the same clause. *)
let with_inversions e (p : Session.problem) (ctx : Context.t) ~captures
    (node : Session.node) (first : Parse.with_expr) written rest =
  let items, patterns, rest, rewrites =
    inversion_group e ctx first written rest
  in
  let items = List.map (with_item e ctx ~prefix:p.flexible) items in
  let patterns = scope_inversions e patterns in
  let inline_count = List.length patterns in
  let inline_names =
    if rest = [] && rewrites = [] then []
    else List.fold_left (inline_names e) [] patterns
  in
  let continuation =
    {
      node with
      Session.token = written.Parse.first;
      rewrites;
      using_ = [];
      withs = rest;
    }
  in
  (* A following rewrite acts on the inverted value. Carry enclosing
     arguments at the refined type, excluding names bound here. *)
  let arguments =
    if rest <> [] || rewrites = [] || p.flexible = 0 then []
    else
      let bound = Session.Spellings.of_list (List.map fst inline_names) in
      List.filter
        (fun (_, name) -> not (Session.Spellings.mem name bound))
        (with_arguments e ctx p.flexible [ continuation ])
  in
  Abstraction.abstract ~inline_count ~captures ~arguments e p ctx node.token
    items (fun of_parent inherited _ slots _ ->
      let is_inherited name =
        List.exists
          (fun (binding : Session.binding) ->
            Term.tick e.Session.core;
            String.equal binding.name name)
          inherited
      in
      let bindings = ref inherited in
      List.iteri
        (fun index name ->
          let level = ctx.level - 1 - index in
          Term.tick e.core;
          if level >= p.flexible && name <> "" && not (is_inherited name) then
            bindings :=
              { Session.name; slot = of_parent.(level); token = node.token }
              :: !bindings)
        ctx.names;
      let row =
        {
          (unmatched_row
             { Session.node = continuation; rewrites; inline_names })
          with
          bindings = !bindings;
        }
      in
      let rec add index row = function
        | [] -> row
        | pattern :: rest ->
            add (index + 1) (Patterns.absorb row (pattern, slots.(index))) rest
      in
      [ add 0 row patterns ])

(* Match a with-clause's patterns with the parent's exposed arguments. *)
let rec align_patterns e (child : Session.node) row
    (exposed : Session.exposed list) (patterns : Session.arg_pattern list) =
  match (exposed, patterns) with
  | [], [] -> row
  | [], extra :: _ ->
      Session.fail e extra.origin
        "this with-clause has more patterns than its parent"
  | argument :: exposed, pattern :: rest
    when argument.exposed_visibility = pattern.visibility
         &&
         match pattern.argument with
         | None -> true
         | Some name -> String.equal name argument.exposed_name ->
      let row =
        match (argument.retained_at, pattern.pattern) with
        | Some at, Session.P_con (_, _, origin) when origin < at -> row
        | Some _, _ ->
            Session.unsupported e pattern.origin
              "a new pattern for a record retained across a rewrite"
        | None, _ -> Patterns.absorb row (pattern.pattern, argument.exposed_slot)
      in
      align_patterns e child row exposed rest
  | argument :: exposed, _ when argument.exposed_visibility <> Term.Explicit ->
      align_patterns e child row exposed patterns
  | _ :: _, [] ->
      Session.fail e child.token
        "this with-clause has fewer patterns than its parent"
  | _ :: _, pattern :: _ ->
      Session.fail e pattern.origin "unexpected hidden pattern"

(* The row of a with-clause, whose last patterns match the scrutinees. *)
let with_clause_row e (child : Session.node) with_patterns ~inherited exposed =
  let scrutinee pattern : Session.arg_pattern =
    {
      visibility = Term.Explicit;
      argument = None;
      pattern;
      origin = child.token;
    }
  in
  let patterns = child.patterns @ List.map scrutinee with_patterns in
  let row =
    unmatched_row
      { Session.node = child; rewrites = child.rewrites; inline_names = [] }
  in
  let row = align_patterns e child row exposed patterns in
  (* The with-function takes the abstracted values before the
     parent's variables whose types mention them, and Agda's
     coverage checker splits on the leftmost blocking variable of
     that telescope. Splitting an equation such as [eq : w ≡ just u]
     before [w] would solve [w] and leave a later [w = nothing]
     clause unreachable. *)
  let active =
    List.stable_sort
      (fun (_, left) (_, right) -> Int.compare left right)
      row.Session.active
  in
  { row with active; bindings = inherited @ row.bindings }

(* [with e₁ | e₂] followed by the with-clauses in [node]'s children. *)
let with_clauses e (p : Session.problem) ctx ~captures (node : Session.node) =
  (* Pinned Agda scopes a where block on a with clause over its
     with-expressions, not over the with-clauses below it. The block's
     module binds the clause's variables, so a with-expression may not
     reduce to one of them. *)
  let infer ~prefix ctx = List.map (with_item e ctx ~prefix) node.withs in
  let items =
    match node.where_ with
    | Some (Parse.Local_where declarations) ->
        e.Session.hooks.local_block e ctx declarations (fun inner ->
            infer ~prefix:inner.Context.level inner)
    | Some (Parse.Named_where _) | None -> infer ~prefix:p.flexible ctx
  in
  let items, patterns_for = project_tag e p ctx node.children items in
  let arguments = with_arguments e ctx p.flexible node.children in
  Abstraction.abstract ~captures ~arguments e p ctx node.token items
    (fun _ inherited _ _ exposed ->
      List.map
        (fun child ->
          with_clause_row e child (patterns_for child) ~inherited exposed)
        node.children)

let with_ e p (ctx : Context.t) (rhs : Session.rhs) =
  let node = rhs.node in
  node.used <- true;
  let captures =
    List.filter_map
      (fun (name, token) ->
        let index = Context.lookup ctx name in
        if index < 0 then None
        else Some { Session.name; token; slot = ctx.level - 1 - index })
      rhs.inline_names
  in
  match node.withs with
  | ({ inversion = Some (written, _); _ } as first) :: rest ->
      with_inversions e p ctx ~captures node first written rest
  | _ -> with_clauses e p ctx ~captures node
