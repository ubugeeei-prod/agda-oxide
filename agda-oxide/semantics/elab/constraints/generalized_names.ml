(* Add the generalizable variable that [name] refers to, unless a local
   binder hides it or it was found before. *)
let add e ctx bound name found =
  if List.exists (String.equal name) bound || Context.lookup ctx name >= 0 then
    found
  else
    match Scope.find e.Session.scope name with
    | Some { entity = Session.Generalizable index; _ }
      when not (List.exists (fun (other, _) -> Int.equal index other) found) ->
        (index, name) :: found
    | _ -> found

(* Generalizable variables mentioned by a signature, with the spelling of
   their first use. The [bound] names are local binders. *)
let rec generalized e ctx bound (expr : Parse.expr) found =
  match expr.form with
  | Parse.Ident when expr.first = expr.last ->
      add e ctx bound (Session.text e expr.first) found
  | Parse.Raw_app atoms ->
      List.fold_left
        (fun found atom -> generalized e ctx bound atom found)
        found atoms
  | Parse.Paren inner
  | Parse.Braces inner
  | Parse.Double_braces inner
  | Parse.Dot inner
  | Parse.Named (_, inner) ->
      generalized e ctx bound inner found
  | Parse.Arrow (domain, codomain) | Parse.Erased_arrow (_, domain, codomain) ->
      generalized e ctx bound codomain (generalized e ctx bound domain found)
  | Parse.Lambda (bindings, body) | Parse.Pi (bindings, body) ->
      let bound, found =
        List.fold_left (in_binding e ctx) (bound, found) bindings
      in
      generalized e ctx bound body found
  | Parse.Do (statements, result) | Parse.Do_continuation (statements, result)
    -> (
      let bound, found =
        List.fold_left (in_statement e ctx) (bound, found) statements
      in
      match result with
      | Parse.Do_result value -> generalized e ctx bound value found
      | Parse.Do_absurd { value; _ } -> in_bound_value e ctx bound value found)
  | _ -> found

and in_binding e ctx (bound, found) (binding : Parse.binding) =
  let found =
    match binding.type_ with
    | Some type_ -> generalized e ctx bound type_ found
    | None -> found
  in
  (List.map (Session.text e) binding.names @ bound, found)

(* A [do] block also mentions the operators that it stands for. *)
and in_statement e ctx (bound, found) = function
  | Parse.Do_let _ -> (bound, found)
  | Parse.Do_then action ->
      let found = add e ctx bound "_>>_" found in
      (bound, generalized e ctx bound action found)
  | Parse.Do_bind { name; value; _ } ->
      let found = in_bound_value e ctx bound value found in
      (Session.text e name :: bound, found)
  | Parse.Do_match { value; alternatives; _ } ->
      let in_alternative found (clause : Parse.lam_clause) =
        match clause.body with
        | Some body -> generalized e ctx bound body found
        | None -> found
      in
      let found = in_bound_value e ctx bound value found in
      (bound, List.fold_left in_alternative found alternatives)

and in_bound_value e ctx bound value found =
  generalized e ctx bound value (add e ctx bound "_>>=_" found)

(* The same for a parsed application, in the order of the source: an infix
   operator comes after its first operand. *)
let rec generalized_tree e ctx (tree : Parse.expr Mixfix.tree) found =
  let operands trees found =
    List.fold_left
      (fun found tree -> generalized_tree e ctx tree found)
      found trees
  in
  match tree with
  | Mixfix.Leaf
      { form = Parse.Paren ({ form = Parse.Raw_app _; _ } as inner); _ } ->
      generalized_tree e ctx (Operators.tree_of e ctx inner) found
  | Mixfix.Leaf expr -> generalized e ctx [] expr found
  | Mixfix.Apply (head, arguments) -> operands (head :: arguments) found
  | Mixfix.Operator (name, _, first :: rest)
  | Mixfix.Section (Mixfix.After, name, _, first :: rest)
    when String.starts_with ~prefix:"_" name ->
      generalized_tree e ctx first found |> add e ctx [] name |> operands rest
  | Mixfix.Operator (name, _, arguments)
  | Mixfix.Section (_, name, _, arguments)
  | Mixfix.Section_ends (name, _, _, arguments)
  | Mixfix.Section_holes (name, _, _, arguments) ->
      add e ctx [] name found |> operands arguments
  | Mixfix.Section_operand _ -> found
