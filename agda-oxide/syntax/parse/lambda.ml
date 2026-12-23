module Tokens = Grammar_tokens

(* Whether the brace at the cursor opens clauses rather than a hidden binder.
   A colon at the top level starts a hidden binder's type. Otherwise a
   clause has a top-level arrow or contains an absurd pattern, which may
   be nested inside a constructor pattern. *)
let extended_lambda_follows (cursor : Cursor.cursor) =
  let rec clause_follows position ~depth =
    let next = position + 1 in
    match Cursor.raw_kind cursor position with
    | Lex.End -> false
    | (Lex.Colon | Lex.Right_brace) when depth = 0 -> false
    | Lex.Arrow when depth = 0 -> true
    | Lex.Left_paren when Cursor.raw_kind cursor next = Lex.Right_paren -> true
    | Lex.Left_paren | Lex.Left_brace -> clause_follows next ~depth:(depth + 1)
    | Lex.Right_paren | Lex.Right_brace -> clause_follows next ~depth:(depth - 1)
    | Lex.Left_instance -> clause_follows next ~depth:(depth + 2)
    | Lex.Right_instance -> clause_follows next ~depth:(depth - 2)
    | _ -> clause_follows next ~depth
  in
  clause_follows (cursor.position + 1) ~depth:0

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

(* [()] or [{}], which has no body. *)
let absurd_lambda cursor first visibility =
  ignore (Cursor.take cursor);
  ignore (Cursor.take cursor);
  Cursor.node cursor first (Concrete.Absurd_lambda visibility)

(* [{ c x → e ; … }]. *)
let braced_clauses ~lambda_clause cursor =
  ignore (Cursor.take cursor);
  let clauses = ref [ lambda_clause cursor ~closing:Lex.Right_brace ] in
  while Cursor.accept cursor Lex.Semicolon do
    clauses := lambda_clause cursor ~closing:Lex.Right_brace :: !clauses
  done;
  Cursor.expect cursor Lex.Right_brace;
  List.rev !clauses

let ignore_attribute (cursor : Cursor.cursor) attribute =
  cursor.ignored_attributes <- attribute :: cursor.ignored_attributes

(* The tokens of the attributes after the first one. *)
let further_erasures cursor =
  let rec read reversed =
    match Tokens.optional_erasure cursor with
    | Some (erasure : Concrete.erasure) -> read (erasure.at :: reversed)
    | None -> List.rev reversed
  in
  read []

let lambda ~expression ~lambda_clause ~where_clause ~bindings
    (cursor : Cursor.cursor) =
  let first = Cursor.take cursor in
  let erasure = Tokens.optional_erasure cursor in
  let further = if erasure = None then [] else further_erasures cursor in
  (* A lambda with clauses keeps the first attribute and warns once for the
     rest. On an absurd lambda every attribute is ignored. *)
  let extended clauses =
    Cursor.node cursor first (Concrete.Ext_lambda (erasure, clauses))
  in
  let warn_repeated () =
    match further with
    | token :: _ -> ignore_attribute cursor (Repeated_erasure token)
    | [] -> ()
  in
  if Cursor.kind cursor = Lex.Left_brace && extended_lambda_follows cursor then (
    warn_repeated ();
    extended (braced_clauses ~lambda_clause cursor))
  else if Cursor.accept_keyword cursor "where" then (
    warn_repeated ();
    let clauses = Cursor.block cursor where_clause in
    if clauses = [] then Cursor.fail cursor "expected lambda clauses";
    extended clauses)
  else
    match (absurd_lambda_visibility cursor, erasure) with
    | Some Explicit, erasure ->
        Option.iter
          (fun ({ at; _ } : Concrete.erasure) ->
            List.iter
              (fun token -> ignore_attribute cursor (Absurd_attribute token))
              (at :: further))
          erasure;
        absurd_lambda cursor first Explicit
    | _, Some _ ->
        Cursor.fail cursor "an erased pattern-matching lambda needs clauses"
    | Some visibility, None -> absurd_lambda cursor first visibility
    | None, None ->
        let bindings = bindings cursor in
        if bindings = [] then Cursor.fail cursor "a lambda needs a binder";
        (* [λ x ()] binds [x] and is then absurd in its next argument. *)
        let body =
          match absurd_lambda_visibility cursor with
          | Some visibility ->
              let first = Cursor.token_at cursor cursor.position in
              absurd_lambda cursor first visibility
          | None ->
              Cursor.expect cursor Lex.Arrow;
              expression cursor
        in
        Cursor.node cursor first (Concrete.Lambda (bindings, body))
