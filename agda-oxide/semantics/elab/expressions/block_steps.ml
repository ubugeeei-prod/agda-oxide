(* Parenthesized operands preserve the block's grouping and prevent an
   operand from becoming an implicit argument or a postfix projection. *)
let parenthesize (expr : Parse.expr) = { expr with form = Paren expr }

let operand expr : Operators.argument =
  {
    arg_visibility = Term.Explicit;
    arg_name = None;
    arg_tree = Mixfix.Leaf (parenthesize expr);
    arg_binders = [];
    arg_checker = None;
  }

let result_value = function
  | Parse.Do_result value | Parse.Do_absurd { value; _ } -> value

let first_token = function
  | Parse.Do_then value -> value.first
  | Parse.Do_let (token, _) -> token
  | Parse.Do_bind { name; _ } -> name
  | Parse.Do_match { pattern; _ } -> pattern.first

(* The rest of a block as an expression: its result alone when no statement
   is left. *)
let continued statements result : Parse.expr =
  let block first : Parse.expr =
    {
      first;
      last = (result_value result).last;
      form = Do_continuation (statements, result);
    }
  in
  match (statements, result) with
  | [], Parse.Do_result value -> value
  | [], Parse.Do_absurd { pattern; _ } -> block pattern.first
  | statement :: _, _ -> block (first_token statement)

(* The function that takes the value of [pattern ← action] apart: the rest
   of the block for the pattern, and then the written alternatives. *)
let matching statements result (pattern : Parse.expr) alternatives : Parse.expr
    =
  let main : Parse.lam_clause =
    {
      patterns = [ pattern ];
      body = Some (continued statements result);
      local_where = None;
    }
  in
  let clause (clause : Parse.lam_clause) =
    { clause with patterns = List.map parenthesize clause.patterns }
  in
  {
    first = pattern.first;
    last = (result_value result).last;
    form = Ext_lambda (None, List.map clause (main :: alternatives));
  }

let names_constructor e ctx token name =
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
let resolve_names e ctx (origin : Parse.expr) statements result =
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
        when names_constructor e ctx name (Operators.binder_spelling e name) ->
          let pattern = { Parse.first = name; last = name; form = Ident } in
          Parse.Do_match { pattern; arrow; value; alternatives = [] }
      | statement -> statement)
    statements
