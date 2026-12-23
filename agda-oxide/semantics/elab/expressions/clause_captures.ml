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
