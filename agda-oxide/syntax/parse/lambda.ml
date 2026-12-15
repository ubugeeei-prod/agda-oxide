module Tokens = Grammar_tokens

let extended_lambda_follows (cursor : Cursor.cursor) =
  (* A colon at the top level starts a hidden binder's type. Otherwise a
     clause has a top-level arrow or contains an absurd pattern, which may
     be nested inside a constructor pattern. *)
  let depth = ref 0 in
  let position = ref (cursor.position + 1) in
  let found = ref false in
  let running = ref true in
  while !running && not !found do
    (match Cursor.raw_kind cursor !position with
    | Lex.End -> running := false
    | Lex.Colon when !depth = 0 -> running := false
    | Lex.Left_paren
      when Cursor.raw_kind cursor (!position + 1) = Lex.Right_paren ->
        found := true
    | Lex.Left_paren | Lex.Left_brace -> incr depth
    | Lex.Right_paren -> decr depth
    | Lex.Left_instance -> depth := !depth + 2
    | Lex.Right_instance -> depth := !depth - 2
    | Lex.Right_brace -> if !depth = 0 then running := false else decr depth
    | Lex.Arrow -> if !depth = 0 then found := true
    | _ -> ());
    incr position
  done;
  !found

let lambda_clause ~atom ~expression cursor ~closing : Concrete.lam_clause =
  let patterns = ref [] in
  while Tokens.starts_atom cursor do
    patterns := atom cursor :: !patterns
  done;
  if !patterns = [] then Cursor.fail cursor "expected a lambda clause pattern";
  (* An absurd clause has no arrow. In a [λ where] block it also ends where
     an enclosing delimiter closes the layout, as in [(λ where ())]. *)
  let ends_clause () =
    match Cursor.kind cursor with
    | Lex.Semicolon | Lex.End -> true
    | Lex.Right_paren | Lex.Right_brace | Lex.Right_instance ->
        closing = Lex.End || Cursor.kind cursor = closing
    | other -> other = closing
  in
  let body =
    if Cursor.accept cursor Lex.Arrow then Some (expression cursor)
    else if ends_clause () then None
    else Cursor.fail cursor "expected a lambda clause arrow"
  in
  { patterns = List.rev !patterns; body; local_where = None }

let absurd_lambda_visibility (cursor : Cursor.cursor) =
  let closes delimiter =
    Cursor.raw_kind cursor (cursor.position + 1) = delimiter
  in
  match Cursor.kind cursor with
  | Lex.Left_paren when closes Lex.Right_paren -> Some Concrete.Explicit
  | Lex.Left_brace when closes Lex.Right_brace -> Some Concrete.Implicit
  | _ -> None

let lambda ~expression ~lambda_clause ~where_clause ~bindings
    (cursor : Cursor.cursor) =
  let first = Cursor.take cursor in
  let erasure = Tokens.optional_erasure cursor in
  (* On an absurd lambda every attribute is ignored. A lambda with
     clauses keeps the first one and warns once for the rest. *)
  let rec more reversed =
    match Tokens.optional_erasure cursor with
    | Some quantity -> more (quantity.at :: reversed)
    | None -> List.rev reversed
  in
  let extras = if erasure = None then [] else more [] in
  let repeated () =
    match extras with
    | [] -> ()
    | token :: _ ->
        cursor.ignored_attributes <-
          Concrete.Repeated_erasure token :: cursor.ignored_attributes
  in
  if Cursor.kind cursor = Lex.Left_brace && extended_lambda_follows cursor then (
    repeated ();
    ignore (Cursor.take cursor);
    let clauses = ref [ lambda_clause cursor ~closing:Lex.Right_brace ] in
    while Cursor.accept cursor Lex.Semicolon do
      clauses := lambda_clause cursor ~closing:Lex.Right_brace :: !clauses
    done;
    Cursor.expect cursor Lex.Right_brace;
    Cursor.node cursor first (Concrete.Ext_lambda (erasure, List.rev !clauses)))
  else if Cursor.accept_keyword cursor "where" then (
    repeated ();
    let clauses = Cursor.block cursor where_clause in
    if clauses = [] then Cursor.fail cursor "expected lambda clauses";
    Cursor.node cursor first (Concrete.Ext_lambda (erasure, clauses)))
  else if
    Cursor.kind cursor = Lex.Left_paren
    && Cursor.raw_kind cursor (cursor.position + 1) = Lex.Right_paren
  then (
    Option.iter
      (fun (quantity : Concrete.erasure) ->
        List.iter
          (fun token ->
            cursor.ignored_attributes <-
              Concrete.Absurd_attribute token :: cursor.ignored_attributes)
          (quantity.at :: extras))
      erasure;
    ignore (Cursor.take cursor);
    ignore (Cursor.take cursor);
    Cursor.node cursor first (Concrete.Absurd_lambda Concrete.Explicit))
  else if erasure <> None then
    Cursor.fail cursor "an erased pattern-matching lambda needs clauses"
  else if
    Cursor.kind cursor = Lex.Left_brace
    && Cursor.raw_kind cursor (cursor.position + 1) = Lex.Right_brace
  then (
    ignore (Cursor.take cursor);
    ignore (Cursor.take cursor);
    Cursor.node cursor first (Concrete.Absurd_lambda Concrete.Implicit))
  else
    let bindings = bindings cursor in
    if bindings = [] then Cursor.fail cursor "a lambda needs a binder";
    (* [λ x ()] binds [x] and is then absurd in its next argument. *)
    let body =
      match absurd_lambda_visibility cursor with
      | Some visibility ->
          let absurd = Cursor.take cursor in
          ignore (Cursor.take cursor);
          Cursor.node cursor absurd (Concrete.Absurd_lambda visibility)
      | None ->
          Cursor.expect cursor Lex.Arrow;
          expression cursor
    in
    Cursor.node cursor first (Concrete.Lambda (bindings, body))
