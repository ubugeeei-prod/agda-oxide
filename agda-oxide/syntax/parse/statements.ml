let do_block ~statement cursor =
  let first = Cursor.take cursor in
  if Cursor.kind cursor = Lex.Left_brace then
    Cursor.unsupported cursor "explicit braces in a do block";
  let depth = cursor.Cursor.depth in
  let statements = Cursor.block cursor statement in
  cursor.depth <- depth;
  let rec visible_absurd pattern =
    match pattern.Concrete.form with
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
    let declarations = Cursor.block cursor cursor.Cursor.declaration in
    if Cursor.keyword cursor "in" then
      (* [let ds in e] is an ordinary expression statement. *)
      Concrete.Do_then (let_body cursor first declarations)
    else (
      if declarations = [] then Cursor.fail cursor "expected a declaration";
      Concrete.Do_let (first, declarations))
  else do_statement_after_let cursor

(* Each alternative matches the one bound value: [suc k → e] is the
   pattern [suc k] forms one argument. *)
let alternative cursor clause =
  match clause with
  | { Concrete.patterns = first :: _ :: _ as atoms; _ } as clause ->
      let last = List.nth atoms (List.length atoms - 1) in
      Cursor.spend cursor;
      {
        clause with
        Concrete.patterns =
          [
            {
              Concrete.first = first.Concrete.first;
              Concrete.last = last.Concrete.last;
              Concrete.form = Concrete.Raw_app atoms;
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
          if Lex.kind cursor.Cursor.tokens name = Lex.Underscore then
            Concrete.Underscore
          else Concrete.Ident
        in
        Cursor.spend cursor;
        let pattern =
          { Concrete.first = name; Concrete.last = name; Concrete.form }
        in
        Concrete.Do_match { pattern; arrow; value; alternatives }
    | Concrete.Do_match bind -> Concrete.Do_match { bind with alternatives }
    | Concrete.Do_then _ | Concrete.Do_let _ ->
        Cursor.fail_at where "a where block in a do block needs a bind")
  else statement

let do_bind ~expression cursor =
  let statement = expression cursor in
  let arrow (expr : Concrete.expr) =
    expr.Concrete.first = expr.last
    &&
    let tokens = cursor.Cursor.tokens in
    Lex.matches tokens expr.first "←" || Lex.matches tokens expr.first "<-"
  in
  let bound_value (separator : Concrete.expr) = function
    | [] ->
        Cursor.fail_at separator.Concrete.first "a do bind needs an expression"
    | [ value ] -> value
    | first :: _ as rest ->
        Cursor.node cursor first.Concrete.first (Concrete.Raw_app rest)
  in
  match statement.Concrete.form with
  | Concrete.Raw_app atoms -> (
      match List.find_opt arrow atoms with
      | None -> Concrete.Do_then statement
      | Some separator -> (
          match atoms with
          | {
              Concrete.first = name;
              Concrete.last;
              Concrete.form = Concrete.Ident | Concrete.Underscore;
            }
            :: delimiter :: rest
            when name = last && delimiter == separator ->
              Concrete.Do_bind
                {
                  name;
                  arrow = separator.Concrete.first;
                  value = bound_value separator rest;
                }
          | first :: _ when first != separator ->
              let rec split pattern = function
                | atom :: rest when atom == separator -> (List.rev pattern, rest)
                | atom :: rest -> split (atom :: pattern) rest
                | [] -> (List.rev pattern, [])
              in
              let pattern, rest = split [] atoms in
              let pattern =
                match pattern with
                | [ pattern ] -> pattern
                | _ ->
                    let last = List.nth pattern (List.length pattern - 1) in
                    Cursor.spend cursor;
                    {
                      Concrete.first = first.Concrete.first;
                      Concrete.last = last.Concrete.last;
                      Concrete.form = Concrete.Raw_app pattern;
                    }
              in
              Concrete.Do_match
                {
                  pattern;
                  arrow = separator.first;
                  value = bound_value separator rest;
                  alternatives = [];
                }
          | _ -> Cursor.fail_at separator.first "a do bind needs a pattern"))
  | _ -> Concrete.Do_then statement
