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
  match Eval.force e.core type_ with
  | Term.VDef (id, spine) when id = equality -> (
      let spine = Session.arguments_of_spine e spine in
      let spine =
        if (Term.datatype_info e.core equality).parameters = 2 then
          Term.zero_level :: spine
        else spine
      in
      match spine with
      | [ level; carrier; left; right ] ->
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
                    ( term,
                      Eval.quote e.core size level,
                      Eval.quote e.core size right );
              }
          in
          let inline_count = if reflexive then 1 else 0 in
          let rec returned_capture (expr : Parse.expr) =
            match expr.form with
            | Parse.Paren inner ->
                Term.tick e.core;
                returned_capture inner
            | Parse.Ident when expr.first = expr.last ->
                let name = Session.text e expr.first in
                let index = Context.lookup ctx name in
                let slot = size - 1 - index in
                if
                  index >= 0 && slot < p.flexible && Context.slot_bound ctx slot
                then Some (slot, name)
                else None
            | _ -> None
          in
          (* A global callee cannot consume the old enclosing context
             through hidden section arguments. A sibling definition can,
             so keep its captures in their original positions. *)
          let argument_capture (expr : Parse.expr) =
            match expr.form with
            | Parse.Record_expr fields ->
                (* A field lambda can pass enclosing evidence to a global
                   function after the rewrite. Keep its binders local. *)
                List.fold_left
                  (fun found (_, (field : Parse.expr)) ->
                    Term.tick e.core;
                    match field.form with
                    | Parse.Lambda (bindings, body)
                      when List.for_all
                             (fun (b : Parse.binding) ->
                               b.pattern = None && b.local = None)
                             bindings ->
                        let bind names token =
                          Term.tick e.core;
                          Scope.Names.add (Session.text e token) () names
                        in
                        let bound =
                          List.fold_left
                            (fun names (b : Parse.binding) ->
                              List.fold_left bind names b.names)
                            (Scope.no_names ()) bindings
                        in
                        List.fold_left
                          (fun found ((_, name) as arg) ->
                            if Scope.Names.mem name bound then found
                            else arg :: found)
                          found
                          (enclosing_arguments e ctx p.flexible body [])
                    | _ -> found)
                  [] fields
            | Parse.Raw_app ({ form = Ident; first; last } :: arguments)
              when first = last -> (
                let name = Session.text e first in
                match Scope.find e.scope name with
                | Some { entity = Session.Global { prefix = 0; _ }; _ }
                  when Context.lookup ctx name < 0 ->
                    List.filter_map returned_capture arguments
                | _ -> [])
            | _ -> []
          in
          let capture, arguments =
            match
              ( rhs.rewrites,
                rhs.node.withs,
                rhs.node.using_,
                rhs.node.where_,
                rhs.node.body )
            with
            | _, (_ :: _ as items), [], None, None
              when p.flexible > 0 && not reflexive ->
                let arguments =
                  List.fold_left
                    (fun found (item : Parse.with_expr) ->
                      match item.expression.form with
                      | Parse.Raw_app _ when item.inversion = None ->
                          enclosing_arguments e ctx p.flexible item.expression
                            found
                      | _ -> found)
                    [] items
                in
                (None, arguments)
            | _, [], [], None, Some ({ form = Parse.Raw_app _; _ } as expr)
              when p.flexible > 0 && not reflexive ->
                (None, enclosing_arguments e ctx p.flexible expr [])
            | _ :: _, [], [], None, Some expr when not reflexive ->
                (* A returned variable can depend on every endpoint in a
                   chain. Transport it alongside later equation arguments. *)
                (None, Option.to_list (returned_capture expr))
            | [], [], [], None, Some expr when not reflexive -> (
                match returned_capture expr with
                | Some _ as found -> (found, [])
                | None -> (None, argument_capture expr))
            | [], [], [], Some (Parse.Local_where declarations), Some expr
              when (not reflexive)
                   && List.for_all
                        (function
                          | { Parse.decl = Open { arguments = []; _ }; _ } ->
                              true
                          | _ -> false)
                        declarations ->
                (None, argument_capture expr)
            | _ -> (None, [])
          in
          (* A later equation can consume a proof indexed by more than
             one earlier endpoint. Start transporting it at the first
             rewrite that changes its type. *)
          let arguments =
            if reflexive || p.flexible = 0 then arguments
            else
              List.fold_left
                (fun found next ->
                  enclosing_arguments e ctx p.flexible next found)
                arguments rhs.rewrites
          in
          let retain_records, captures =
            Abstraction.rewrite_records e p ctx rhs token ~reflexive
          in
          Abstraction.abstract ~retain_records ~captures ~inline_count ?capture
            ~arguments e p ctx token [ item ]
            (fun of_parent _ equation_slots value_slots _ ->
              let refl =
                match Session.builtin e "REFL" with
                | Some refl -> refl
                | None -> raise (Term.Internal "REFL builtin")
              in
              let proof_slot =
                if reflexive then value_slots.(0) else equation_slots.(0)
              in
              let bindings = ref [] in
              List.iteri
                (fun index name ->
                  let level = size - 1 - index in
                  if level >= p.flexible && name <> "" then
                    bindings :=
                      { Session.name; slot = of_parent.(level); token }
                      :: !bindings)
                ctx.names;
              [
                {
                  Session.rhs;
                  active = [ (Session.P_con ([ refl ], [], token), proof_slot) ];
                  bindings = !bindings;
                  dots = [];
                  inexact = false;
                  erased_pattern = false;
                  rest = [];
                  trailing = Session.As_written;
                };
              ])
      | _ -> raise (Term.Internal "equality arguments"))
  | other ->
      Session.fail e token
        ("rewrite needs a proof of an equation, but this has type "
       ^ Session.show e ctx other)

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

let with_ e p ctx (rhs : Session.rhs) =
  let node = rhs.Session.node in
  node.Session.used <- true;
  let captures =
    List.filter_map
      (fun (name, token) ->
        let index = Context.lookup ctx name in
        if index < 0 then None
        else Some { Session.name; token; slot = ctx.Context.level - 1 - index })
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
      let patterns = scope_inversions e patterns in
      let inline_count = List.length patterns in
      let inline_names =
        if rest = [] && rewrites = [] then []
        else List.fold_left (inline_names e) [] patterns
      in
      let continuation =
        {
          node with
          Session.token = written.first;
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
          let bindings = ref inherited in
          List.iteri
            (fun index name ->
              let level = ctx.level - 1 - index in
              Term.tick e.Session.core;
              if
                level >= p.flexible && name <> ""
                && not
                     (List.exists
                        (fun (binding : Session.binding) ->
                          Term.tick e.core;
                          String.equal binding.Session.name name)
                        inherited)
              then
                bindings :=
                  { Session.name; slot = of_parent.(level); token = node.token }
                  :: !bindings)
            ctx.names;
          let row : Session.row =
            {
              rhs = { Session.node = continuation; rewrites; inline_names };
              active = [];
              bindings = !bindings;
              dots = [];
              inexact = false;
              erased_pattern = false;
              rest = [];
              trailing = Session.As_written;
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
      let arguments = with_arguments e ctx p.flexible node.children in
      Abstraction.abstract ~captures ~arguments e p ctx node.token items
        (fun _ inherited _ _ exposed ->
          List.map
            (fun (child : Session.node) ->
              let patterns =
                child.Session.patterns
                @ List.map
                    (fun pattern ->
                      {
                        Session.visibility = Term.Explicit;
                        argument = None;
                        pattern;
                        origin = child.token;
                      })
                    (patterns_for child)
              in
              let row : Session.row =
                {
                  rhs =
                    {
                      Session.node = child;
                      rewrites = child.rewrites;
                      inline_names = [];
                    };
                  active = [];
                  bindings = [];
                  dots = [];
                  inexact = false;
                  erased_pattern = false;
                  rest = [];
                  trailing = Session.As_written;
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
                    let row =
                      match (argument.retained_at, pattern.pattern) with
                      | Some at, Session.P_con (_, _, origin) when origin < at
                        ->
                          row
                      | Some _, _ ->
                          Session.unsupported e pattern.origin
                            "a new pattern for a record retained across a \
                             rewrite"
                      | None, _ ->
                          Patterns.absorb row
                            (pattern.pattern, argument.exposed_slot)
                    in
                    align row exposed rest
                | argument :: exposed, _
                  when argument.Session.exposed_visibility <> Term.Explicit ->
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
              { row with Session.active; bindings = inherited @ row.bindings })
            node.children)
