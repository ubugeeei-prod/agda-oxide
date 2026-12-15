let rewrite e p ctx (equation : Parse.expr) (rhs : Session.rhs) =
  let token = equation.first in
  let equality = Abstraction.equality_type e token in
  let term, type_ = Expression.infer e ctx equation in
  let term, type_ = Heads.insert_implicit e ctx term type_ in
  Metas.settle e;
  (* A postponed argument can determine the head of the left endpoint.
     Retry before abstracting occurrences into the helper telescope.
     Final checks for unresolved goals still belong to the declaration. *)
  if Core.postponed e.Session.core <> [] then Metas.settle_pending ~defer:true e;
  match Core.force e.core type_ with
  | Core.VDef (id, spine) when id = equality -> (
      let spine = Session.arguments_of_spine e spine in
      let spine =
        if (Core.datatype_info e.core equality).parameters = 2 then
          Core.zero_level :: spine
        else spine
      in
      match spine with
      | [ level; carrier; left; right ] ->
          let size = ctx.Context.level in
          let reflexive = Core.convertible e.core size left right in
          let item =
            if reflexive then
              (* A reflexive rewrite matches the proof directly, so it still
                 requires K if the equality cannot be eliminated without it. *)
              {
                Abstraction.item_binder = Core.explicit "w";
                Abstraction.item_term = term;
                Abstraction.item_value = Session.eval e ctx term;
                Abstraction.item_type = type_;
                Abstraction.item_equation = Abstraction.Plain;
              }
            else
              {
                Abstraction.item_binder = Core.explicit "w";
                Abstraction.item_term = Core.quote e.core size left;
                Abstraction.item_value = left;
                Abstraction.item_type = carrier;
                Abstraction.item_equation =
                  Abstraction.Rewrite_equation
                    ( term,
                      Core.quote e.core size level,
                      Core.quote e.core size right );
              }
          in
          let inline_count = if reflexive then 1 else 0 in
          let rec returned_capture (expr : Parse.expr) =
            match expr.form with
            | Parse.Paren inner ->
                Core.tick e.core;
                returned_capture inner
            | Parse.Ident when expr.first = expr.last ->
                let name = Session.text e expr.first in
                let index = Context.lookup ctx name in
                let slot = size - 1 - index in
                if
                  index >= 0 && slot < p.Session.flexible
                  && Context.slot_bound ctx slot
                then Some (slot, name)
                else None
            | _ -> None
          in
          let capture =
            match
              ( rhs.rewrites,
                rhs.node.withs,
                rhs.node.using_,
                rhs.node.where_,
                rhs.node.body )
            with
            | [], [], [], None, Some expr when not reflexive ->
                returned_capture expr
            | _ -> None
          in
          Abstraction.abstract ~inline_count ?capture e p ctx token [ item ]
            (fun of_parent _ equation_slots value_slots _ ->
              let refl =
                match Session.builtin e "REFL" with
                | Some refl -> refl
                | None -> raise (Core.Internal "REFL builtin")
              in
              let proof_slot =
                if reflexive then value_slots.(0) else equation_slots.(0)
              in
              let bindings = ref [] in
              List.iteri
                (fun index name ->
                  let level = size - 1 - index in
                  if level >= p.Session.flexible && name <> "" then
                    bindings :=
                      {
                        Session.name;
                        Session.slot = of_parent.(level);
                        Session.token;
                      }
                      :: !bindings)
                ctx.names;
              [
                {
                  Session.rhs;
                  Session.active =
                    [ (Session.P_con ([ refl ], [], token), proof_slot) ];
                  Session.bindings = !bindings;
                  Session.dots = [];
                  Session.inexact = false;
                  Session.erased_pattern = false;
                  Session.rest = [];
                  Session.trailing = Session.As_written;
                };
              ])
      | _ -> raise (Core.Internal "equality arguments"))
  | other ->
      Session.fail e token
        ("rewrite needs a proof of an equation, but this has type "
       ^ Session.show e ctx other)

let infer_with_expression e ctx expr =
  let term, type_ = Expression.infer ~defer_constructor:true e ctx expr in
  let core = e.Session.core in
  let rec returns_datatype level = function
    | Core.VPi (binder, _, closure) when binder.Core.visibility <> Core.Explicit
      ->
        Core.tick core;
        returns_datatype (level + 1)
          (Core.force core
             (Core.instantiate core closure (Core.VRigid (level, []))))
    | Core.VDef (id, _) -> Option.is_some (Session.datatype_of e id)
    | _ -> false
  in
  match Core.force core type_ with
  | Core.VPi (binder, _, _) as hidden
    when binder.Core.visibility <> Core.Explicit ->
      (* Agda's inferExprForWith inserts hidden arguments only for an
         eventual data or record result. A branch can use a function
         scrutinee at several different hidden arguments. *)
      if returns_datatype ctx.Context.level hidden then
        Heads.insert_implicit e ctx term hidden
      else (term, type_)
  | reduced -> (term, reduced)

let with_item e ctx ~prefix (with_ : Parse.with_expr) =
  let visibility, irrelevant, expr = Patterns.with_argument with_.expression in
  if
    (irrelevant || visibility <> Core.Explicit)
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
     types. Fresh goals are still checked at the declaration boundary. *)
  if Core.postponed e.core <> [] then Metas.settle_pending ~defer:true e;
  let equation =
    match with_.binder with
    | None -> Abstraction.Plain
    | Some binder -> (
        let equality = Abstraction.equality_type e binder in
        match Option.map (Core.force e.core) (Session.type_of e ctx type_) with
        | Some (Core.VSort (Core.VUniverse level)) ->
            if
              (Core.datatype_info e.core equality).parameters = 2
              && not
                   (Core.convertible e.core ctx.Context.level level
                      Core.zero_level)
            then
              Session.fail e expr.first
                "this equality requires a carrier in Set";
            Abstraction.Bound_equation
              (binder, Core.quote e.core ctx.Context.level level)
        | _ ->
            Session.fail e expr.first
              "cannot determine the universe of this with-expression")
  in
  let value = Session.eval e ctx term in
  (if prefix <> 0 then
     match Core.force e.core value with
     | Core.VRigid (slot, []) when slot < prefix ->
         Session.fail e expr.first
           "cannot with on a variable bound outside this definition"
     | _ -> ());
  {
    Abstraction.item_binder =
      { (Core.explicit "w") with Core.visibility; Core.irrelevant };
    Abstraction.item_term = term;
    Abstraction.item_value = value;
    Abstraction.item_type = type_;
    Abstraction.item_equation = equation;
  }

let rec inline_names e names pattern =
  Core.tick e.Session.core;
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

let closed_head core value =
  match Core.force core value with Core.VDef (_, []) -> true | _ -> false

let visible (binder : Core.binder) =
  binder.visibility = Core.Explicit && not (binder.erased || binder.irrelevant)

let tag_pattern id child =
  let ordinary (arg : Session.arg_pattern) =
    arg.visibility = Core.Explicit && arg.argument = None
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
      (Core.global core id).Core.type_value
      (Session.arguments_of_spine e args)
  in
  match
    (Core.force core pair.Abstraction.item_value, Core.force core fields)
  with
  | Core.VCon (ctor, [ _; _ ]), Core.VPi (binder, carrier, body)
    when ctor = id && visible binder && closed_head core carrier -> (
      let value = Core.project core pair.item_value 0 fst in
      match Core.force core (Core.instantiate core body value) with
      | Core.VPi (second, _, _) when visible second ->
          let term = Core.Proj (pair.item_term, 0, fst) in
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
      match Core.force e.core pair.item_type with
      | Core.VDef (sigma, ([ _; _; _; _ ] as args))
        when Session.builtin e "SIGMA" = Some sigma -> (
          let data = Core.datatype_info e.core sigma in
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

let with_ e p ctx (rhs : Session.rhs) =
  let node = rhs.Session.node in
  node.Session.used <- true;
  let captures =
    List.filter_map
      (fun (name, token) ->
        let index = Context.lookup ctx name in
        if index < 0 then None
        else
          Some
            {
              Session.name;
              Session.token;
              Session.slot = ctx.Context.level - 1 - index;
            })
      rhs.inline_names
  in
  match node.withs with
  | ({ inversion = Some (written, _); _ } as first) :: rest ->
      let rec group items patterns = function
        | ({ Parse.inversion = Some (written, _); starts_group = false; _ } as
           item)
          :: rest ->
            group (item :: items)
              (Patterns.pattern_of e ctx written :: patterns)
              rest
        | rest ->
            let rewrites = (List.hd items).Parse.rewrites_after in
            (List.rev items, List.rev patterns, rest, rewrites)
      in
      let items, patterns, rest, rewrites =
        group [ first ] [ Patterns.pattern_of e ctx written ] rest
      in
      let items = List.map (with_item e ctx ~prefix:p.Session.flexible) items in
      let inline_count = List.length patterns in
      let inline_names =
        if rest = [] && rewrites = [] then []
        else List.fold_left (inline_names e) [] patterns
      in
      let continuation =
        {
          node with
          Session.token = written.first;
          Session.rewrites;
          Session.using_ = [];
          Session.withs = rest;
        }
      in
      Abstraction.abstract ~inline_count ~captures e p ctx node.token items
        (fun of_parent inherited _ slots _ ->
          let bindings = ref inherited in
          List.iteri
            (fun index name ->
              let level = ctx.level - 1 - index in
              Core.tick e.Session.core;
              if
                level >= p.flexible && name <> ""
                && not
                     (List.exists
                        (fun (binding : Session.binding) ->
                          Core.tick e.core;
                          String.equal binding.Session.name name)
                        inherited)
              then
                bindings :=
                  {
                    Session.name;
                    Session.slot = of_parent.(level);
                    Session.token = node.token;
                  }
                  :: !bindings)
            ctx.names;
          let row =
            {
              Session.rhs =
                {
                  Session.node = continuation;
                  Session.rewrites;
                  Session.inline_names;
                };
              Session.active = [];
              Session.bindings = !bindings;
              Session.dots = [];
              Session.inexact = false;
              Session.erased_pattern = false;
              Session.rest = [];
              Session.trailing = Session.As_written;
            }
          in
          let rec add index row = function
            | [] -> row
            | pattern :: rest ->
                add (index + 1)
                  (Patterns.absorb row (pattern, slots.(index)))
                  rest
          in
          [ add 0 row patterns ])
  | ordinary ->
      (* Pinned Agda scopes a where block on a with clause over its
         with-expressions, not over the with-clauses below it. The block's
         module binds the clause's variables, so a with-expression may not
         reduce to one of them. *)
      let infer ~prefix ctx = List.map (with_item e ctx ~prefix) ordinary in
      let items =
        match node.where_ with
        | Some (Parse.Local_where declarations) ->
            e.hooks.local_block e ctx declarations (fun inner ->
                infer ~prefix:inner.Context.level inner)
        | Some (Parse.Named_where _) | None -> infer ~prefix:p.flexible ctx
      in
      let items, patterns_for = project_tag e p ctx node.children items in
      Abstraction.abstract ~captures e p ctx node.token items
        (fun _ inherited _ _ exposed ->
          List.map
            (fun (child : Session.node) ->
              let patterns =
                child.Session.patterns
                @ List.map
                    (fun pattern ->
                      {
                        Session.visibility = Core.Explicit;
                        Session.argument = None;
                        Session.pattern;
                        Session.origin = child.token;
                      })
                    (patterns_for child)
              in
              let row =
                {
                  Session.rhs =
                    {
                      Session.node = child;
                      Session.rewrites = child.rewrites;
                      Session.inline_names = [];
                    };
                  Session.active = [];
                  Session.bindings = [];
                  Session.dots = [];
                  Session.inexact = false;
                  Session.erased_pattern = false;
                  Session.rest = [];
                  Session.trailing = Session.As_written;
                }
              in
              let rec align row (exposed : Session.exposed list)
                  (patterns : Session.arg_pattern list) =
                match (exposed, patterns) with
                | [], [] -> row
                | [], extra :: _ ->
                    Session.fail e extra.Session.origin
                      "this with-clause has more patterns than its parent"
                | argument :: exposed, pattern :: rest
                  when argument.Session.exposed_visibility
                       = pattern.Session.visibility
                       &&
                       match pattern.argument with
                       | None -> true
                       | Some name -> String.equal name argument.exposed_name ->
                    align
                      (Patterns.absorb row
                         (pattern.pattern, argument.exposed_slot))
                      exposed rest
                | argument :: exposed, _
                  when argument.Session.exposed_visibility <> Core.Explicit ->
                    align row exposed patterns
                | _ :: _, [] ->
                    Session.fail e child.token
                      "this with-clause has fewer patterns than its parent"
                | _ :: _, pattern :: _ ->
                    Session.fail e pattern.Session.origin
                      "unexpected hidden pattern"
              in
              let row = align row exposed patterns in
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
              {
                row with
                Session.active;
                Session.bindings = inherited @ row.bindings;
              })
            node.children)
