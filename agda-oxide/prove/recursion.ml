type t = { defined : string option; smaller : string list }

let none = { defined = None; smaller = [] }

(* The first token of a declaration: a clause starts at its left-hand side. *)
let start (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Clause clause -> clause.lhs.first
  | _ -> declaration.token

(* The last declaration of a list that starts at or before [token], and the
   innermost clause inside it. Declarations are in source order. *)
let rec innermost declarations ~token =
  let last =
    List.fold_left
      (fun found declaration ->
        if start declaration <= token then Some declaration else found)
      None declarations
  in
  match last with
  | None -> None
  | Some declaration -> (
      match declaration.decl with
      | Parse.Clause clause -> (
          let local =
            match clause.where_ with
            | Some (Parse.Local_where body) -> innermost body ~token
            | Some (Parse.Named_where { body; _ }) -> innermost body ~token
            | None -> None
          in
          match local with Some _ -> local | None -> Some clause)
      | Parse.Module { body; _ } | Parse.Block (_, body) ->
          innermost body ~token
      | Parse.Record { body = Some body; _ } -> innermost body ~token
      | _ -> None)

let ident tokens (expr : Parse.expr) =
  if expr.first = expr.last then Some (Lex.text tokens expr.first) else None

(* Variables of a pattern, keeping those under a constructor. A
   parenthesized or braced application is a constructor pattern: a
   left-hand side cannot apply anything else. *)
let rec pattern tokens ~under (expr : Parse.expr) found =
  match expr.form with
  | Parse.Ident -> (
      match ident tokens expr with
      | Some name when under -> name :: found
      | _ -> found)
  | Parse.Raw_app items ->
      List.fold_left
        (fun found item -> pattern tokens ~under:true item found)
        found items
  | Parse.Paren inner | Parse.Braces inner | Parse.Double_braces inner ->
      pattern tokens ~under inner found
  | Parse.Named (_, inner) | Parse.As (_, inner) ->
      pattern tokens ~under inner found
  | Parse.Record_expr fields ->
      List.fold_left
        (fun found (_, value) -> pattern tokens ~under:true value found)
        found fields
  | _ -> found

let of_clause tokens (clause : Parse.clause) =
  match clause.lhs.form with
  | Parse.Raw_app (head :: arguments) ->
      {
        defined = ident tokens head;
        smaller =
          List.rev
            (List.fold_left
               (fun found argument ->
                 pattern tokens ~under:false argument found)
               [] arguments);
      }
  | Parse.Ident -> { defined = ident tokens clause.lhs; smaller = [] }
  | _ -> none

let around tokens ~token =
  match Parse.parse tokens with
  | exception (Parse.Error _ | Parse.Resource_exhausted) -> none
  | file -> (
      match innermost (Parse.declarations file) ~token with
      | Some clause -> of_clause tokens clause
      | None -> none)
