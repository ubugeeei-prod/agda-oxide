let do_block ~statement cursor =
  let first = Cursor.take cursor in
  if Cursor.kind cursor = Lex.Left_brace then
    Cursor.unsupported cursor "explicit braces in a do block";
  let depth = cursor.depth in
  let statements = Cursor.block cursor statement in
  cursor.depth <- depth;
  let rec visible_absurd (pattern : Concrete.expr) =
    match pattern.form with
    | Concrete.Absurd -> true
    | Concrete.Paren inner | Concrete.As (_, inner) -> visible_absurd inner
    | _ -> false
  in
  match List.rev statements with
  | Concrete.Do_then result :: statements ->
      Cursor.node cursor first
        (Concrete.Do (List.rev statements, Concrete.Do_result result))
  | Concrete.Do_match { pattern; arrow; value; alternatives = [] } :: statements
    when visible_absurd pattern ->
      Cursor.node cursor first
        (Concrete.Do
           (List.rev statements, Concrete.Do_absurd { pattern; arrow; value }))
  | (Concrete.Do_bind { arrow; _ } | Concrete.Do_match { arrow; _ }) :: _ ->
      Cursor.fail_at arrow
        "a do block must end with an expression or an absurd match"
  | Concrete.Do_let (token, _) :: _ ->
      Cursor.fail_at token
        "a do block must end with an expression or an absurd match"
  | [] -> Cursor.fail cursor "a do block needs a statement"

let do_statement ~let_body ~do_statement_after_let cursor =
  if Cursor.keyword cursor "let" then
    let first = Cursor.take cursor in
    let declarations = Cursor.block cursor cursor.declaration in
    if Cursor.keyword cursor "in" then
      (* [let ds in e] is an ordinary expression statement. *)
      Concrete.Do_then (let_body cursor first declarations)
    else (
      if declarations = [] then Cursor.fail cursor "expected a declaration";
      Concrete.Do_let (first, declarations))
  else do_statement_after_let cursor

(* Each alternative matches the one bound value: [suc k → e] is the
   pattern [suc k] forms one argument. *)
let alternative cursor (clause : Concrete.lam_clause) =
  match clause with
  | { patterns = first :: _ :: _ as atoms; _ } as clause ->
      let last = List.nth atoms (List.length atoms - 1) in
      Cursor.spend cursor;
      {
        clause with
        patterns =
          [
            {
              Concrete.first = first.first;
              last = last.last;
              form = Concrete.Raw_app atoms;
            };
          ];
      }
  | clause -> clause

let do_statement_after_let ~do_bind ~alternative cursor =
  let statement = do_bind cursor in
  if Cursor.keyword cursor "where" then (
    let where = Cursor.take cursor in
    let alternatives = Cursor.block cursor alternative in
    if alternatives = [] then Cursor.fail cursor "expected lambda clauses";
    match statement with
    | Concrete.Do_bind { name; arrow; value } ->
        let form =
          if Lex.kind cursor.tokens name = Lex.Underscore then
            Concrete.Underscore
          else Concrete.Ident
        in
        Cursor.spend cursor;
        let pattern = { Concrete.first = name; last = name; form } in
        Concrete.Do_match { pattern; arrow; value; alternatives }
    | Concrete.Do_match bind -> Concrete.Do_match { bind with alternatives }
    | Concrete.Do_then _ | Concrete.Do_let _ ->
        Cursor.fail_at where "a where block in a do block needs a bind")
  else statement

(* The atoms before [separator], and those after it. *)
let split_at separator atoms =
  let rec split before = function
    | atom :: rest when atom == separator -> (List.rev before, rest)
    | atom :: rest -> split (atom :: before) rest
    | [] -> (List.rev before, [])
  in
  split [] atoms

let bound_value cursor (separator : Concrete.expr) (rest : Concrete.expr list) =
  match rest with
  | [] -> Cursor.fail_at separator.first "a do bind needs an expression"
  | [ value ] -> value
  | first :: _ -> Cursor.node cursor first.first (Concrete.Raw_app rest)

(* The pattern that the atoms before an arrow spell. *)
let bound_pattern cursor (atoms : Concrete.expr list) =
  match atoms with
  | [ pattern ] -> pattern
  | _ ->
      let first = List.hd atoms in
      let last = List.nth atoms (List.length atoms - 1) in
      Cursor.spend cursor;
      { first = first.first; last = last.last; form = Concrete.Raw_app atoms }

let do_bind ~expression (cursor : Cursor.cursor) =
  let statement : Concrete.expr = expression cursor in
  let is_arrow (expr : Concrete.expr) =
    expr.first = expr.last
    &&
    let tokens = cursor.tokens in
    Lex.matches tokens expr.first "←" || Lex.matches tokens expr.first "<-"
  in
  let bind atoms (separator : Concrete.expr) =
    let before, rest = split_at separator atoms in
    let arrow = separator.first in
    match before with
    | [] -> Cursor.fail_at arrow "a do bind needs a pattern"
    | [ { first = name; last; form = Concrete.Ident | Concrete.Underscore } ]
      when name = last ->
        let value = bound_value cursor separator rest in
        Concrete.Do_bind { name; arrow; value }
    | _ ->
        let pattern = bound_pattern cursor before in
        let value = bound_value cursor separator rest in
        Concrete.Do_match { pattern; arrow; value; alternatives = [] }
  in
  match statement.form with
  | Concrete.Raw_app atoms -> (
      match List.find_opt is_arrow atoms with
      | None -> Concrete.Do_then statement
      | Some separator -> bind atoms separator)
  | _ -> Concrete.Do_then statement
