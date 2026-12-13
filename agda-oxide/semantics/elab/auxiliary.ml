open Core
open Context
open Session
open Metas
open Patterns
open Abstraction

let rewrite e p ctx (equation : Parse.expr) rhs =
  let token = equation.first in
  let equality = equality_type e token in
  let term, type_ = Expression.infer e ctx equation in
  let term, type_ = Heads.insert_implicit e ctx term type_ in
  settle e;
  (* A postponed argument can determine the head of the left endpoint.
     Retry before abstracting occurrences into the helper telescope.
     Final checks for unresolved goals still belong to the declaration. *)
  if Core.postponed e.core <> [] then settle_pending ~defer:true e;
  match Core.force e.core type_ with
  | VDef (id, spine) when id = equality -> (
      match arguments_of_spine spine with
      | [ level; carrier; left; right ] ->
          let size = ctx.level in
          let reflexive = Core.convertible e.core size left right in
          let item =
            if reflexive then
              (* A reflexive rewrite matches the proof directly, so it still
                 requires K if the equality cannot be eliminated without it. *)
              {
                item_binder = Core.explicit "w";
                item_term = term;
                item_value = eval e ctx term;
                item_type = type_;
                item_equation = Plain;
              }
            else
              {
                item_binder = Core.explicit "w";
                item_term = Core.quote e.core size left;
                item_value = left;
                item_type = carrier;
                item_equation =
                  Rewrite_equation
                    ( term,
                      Core.quote e.core size level,
                      Core.quote e.core size right );
              }
          in
          let inline_count = if reflexive then 1 else 0 in
          abstract ~inline_count e p ctx token [ item ]
            (fun of_parent _ equation_slots value_slots _ ->
              let refl =
                match builtin e "REFL" with
                | Some refl -> refl
                | None -> raise (Internal "REFL builtin")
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
                      { name; slot = of_parent.(level); token } :: !bindings)
                ctx.names;
              [
                {
                  rhs;
                  active = [ (P_con ([ refl ], [], token), proof_slot) ];
                  bindings = !bindings;
                  dots = [];
                  inexact = false;
                  erased_pattern = false;
                  rest = [];
                  trailing = As_written;
                };
              ])
      | _ -> raise (Internal "equality arguments"))
  | other ->
      fail e token
        ("rewrite needs a proof of an equation, but this has type "
       ^ show e ctx other)

let with_item e ctx ~prefix (with_ : Parse.with_expr) =
  let visibility, irrelevant, expr = with_argument with_.expression in
  if
    (irrelevant || visibility <> Explicit)
    && (with_.binder <> None || with_.inversion <> None)
  then
    unsupported e expr.first "a hidden or irrelevant with-equation or inversion";
  let term, type_ =
    let infer () =
      let term, type_ = Expression.infer e ctx expr in
      Heads.insert_implicit e ctx term type_
    in
    if not irrelevant then infer ()
    else
      let outer = e.erasing in
      e.erasing <- outer + 1;
      Fun.protect ~finally:(fun () -> e.erasing <- outer) infer
  in
  settle e;
  (* As for rewrite, settle blocked implicit arguments before the
     abstraction compares this scrutinee with occurrences in later
     types. Fresh goals are still checked at the declaration boundary. *)
  if Core.postponed e.core <> [] then settle_pending ~defer:true e;
  let equation =
    match with_.binder with
    | None -> Plain
    | Some binder -> (
        ignore (equality_type e binder);
        match Option.map (Core.force e.core) (type_of e ctx type_) with
        | Some (VSort (VUniverse level)) ->
            Bound_equation (binder, Core.quote e.core ctx.level level)
        | _ ->
            fail e expr.first
              "cannot determine the universe of this with-expression")
  in
  let value = eval e ctx term in
  (if prefix <> 0 then
     match Core.force e.core value with
     | VRigid (slot, []) when slot < prefix ->
         fail e expr.first
           "cannot with on a variable bound outside this definition"
     | _ -> ());
  {
    item_binder = { (Core.explicit "w") with visibility; irrelevant };
    item_term = term;
    item_value = value;
    item_type = type_;
    item_equation = equation;
  }

let rec inline_names e names pattern =
  Core.tick e.core;
  match pattern with
  | P_var (name, token) -> (name, token) :: names
  | P_as (name, token, pattern) ->
      inline_names e ((name, token) :: names) pattern
  | P_con (_, arguments, _) ->
      List.fold_left
        (fun names argument -> inline_names e names argument.pattern)
        names arguments
  | P_wild | P_literal _ | P_dot _ | P_absurd _ -> names

let with_ e p ctx (rhs : rhs) =
  let node = rhs.node in
  node.used <- true;
  let captures =
    List.filter_map
      (fun (name, token) ->
        let index = lookup ctx name in
        if index < 0 then None
        else Some { name; token; slot = ctx.level - 1 - index })
      rhs.inline_names
  in
  match node.withs with
  | ({ inversion = Some (written, _); _ } as first) :: rest ->
      let rec group items patterns = function
        | ({ Parse.inversion = Some (written, _); starts_group = false; _ } as
           item)
          :: rest ->
            group (item :: items) (pattern_of e ctx written :: patterns) rest
        | rest ->
            let rewrites = (List.hd items).Parse.rewrites_after in
            (List.rev items, List.rev patterns, rest, rewrites)
      in
      let items, patterns, rest, rewrites =
        group [ first ] [ pattern_of e ctx written ] rest
      in
      let items = List.map (with_item e ctx ~prefix:p.flexible) items in
      let inline_count = List.length patterns in
      let inline_names =
        if rest = [] && rewrites = [] then []
        else List.fold_left (inline_names e) [] patterns
      in
      let continuation =
        { node with token = written.first; rewrites; using_ = []; withs = rest }
      in
      abstract ~inline_count ~captures e p ctx node.token items
        (fun of_parent inherited _ slots _ ->
          let bindings = ref inherited in
          List.iteri
            (fun index name ->
              let level = ctx.level - 1 - index in
              Core.tick e.core;
              if
                level >= p.flexible && name <> ""
                && not
                     (List.exists
                        (fun (binding : binding) ->
                          Core.tick e.core;
                          String.equal binding.name name)
                        inherited)
              then
                bindings :=
                  { name; slot = of_parent.(level); token = node.token }
                  :: !bindings)
            ctx.names;
          let row =
            {
              rhs = { node = continuation; rewrites; inline_names };
              active = [];
              bindings = !bindings;
              dots = [];
              inexact = false;
              erased_pattern = false;
              rest = [];
              trailing = As_written;
            }
          in
          let rec add index row = function
            | [] -> row
            | pattern :: rest ->
                add (index + 1) (absorb row (pattern, slots.(index))) rest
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
                infer ~prefix:inner.level inner)
        | Some (Parse.Named_where _) | None -> infer ~prefix:p.flexible ctx
      in
      abstract ~captures e p ctx node.token items
        (fun _ inherited _ _ exposed ->
          List.map
            (fun (child : node) ->
              let patterns =
                child.patterns
                @ List.map
                    (fun pattern ->
                      {
                        visibility = Explicit;
                        argument = None;
                        pattern;
                        origin = child.token;
                      })
                    child.with_patterns
              in
              let row =
                {
                  rhs =
                    {
                      node = child;
                      rewrites = child.rewrites;
                      inline_names = [];
                    };
                  active = [];
                  bindings = [];
                  dots = [];
                  inexact = false;
                  erased_pattern = false;
                  rest = [];
                  trailing = As_written;
                }
              in
              let rec align row (exposed : exposed list)
                  (patterns : arg_pattern list) =
                match (exposed, patterns) with
                | [], [] -> row
                | [], extra :: _ ->
                    fail e extra.origin
                      "this with-clause has more patterns than its parent"
                | argument :: exposed, pattern :: rest
                  when argument.exposed_visibility = pattern.visibility
                       &&
                       match pattern.argument with
                       | None -> true
                       | Some name -> String.equal name argument.exposed_name ->
                    align
                      (absorb row (pattern.pattern, argument.exposed_slot))
                      exposed rest
                | argument :: exposed, _
                  when argument.exposed_visibility <> Explicit ->
                    align row exposed patterns
                | _ :: _, [] ->
                    fail e child.token
                      "this with-clause has fewer patterns than its parent"
                | _ :: _, pattern :: _ ->
                    fail e pattern.origin "unexpected hidden pattern"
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
                  row.active
              in
              { row with active; bindings = inherited @ row.bindings })
            node.children)
