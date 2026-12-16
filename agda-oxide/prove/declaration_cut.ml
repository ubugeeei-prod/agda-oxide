let start (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Clause clause -> clause.lhs.first
  | _ -> declaration.token

(* A declaration that belongs to the unit before it: another clause of the
   same function, or a pragma. *)
let continues (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Clause _ | Parse.Pragma -> true
  | _ -> false

(* The first token of the next declaration after the unit around [token],
   or [None] when the unit reaches the end of the list and of every list
   around it. [after] is the token that ends the enclosing levels. *)
let rec next_token declarations ~token ~after =
  let rec split before = function
    | declaration :: rest when start declaration <= token ->
        split (declaration :: before) rest
    | rest -> (before, rest)
  in
  match split [] declarations with
  | [], _ -> None
  | containing :: _, rest -> (
      let following =
        match List.find_opt (fun d -> not (continues d)) rest with
        | Some next -> Some (start next)
        | None -> after
      in
      match containing.decl with
      | Parse.Module { body; _ }
      | Parse.Block
          ((Parse.Private | Parse.Abstract | Parse.Instance_block), body) ->
          (* The rest of an enclosing level follows the module's end. *)
          let after =
            match rest with next :: _ -> Some (start next) | [] -> after
          in
          next_token body ~token ~after
      | _ -> following)

let fixity tokens index =
  List.exists (Lex.matches tokens index)
    [ "infix"; "infixl"; "infixr"; "syntax" ]

let cut tokens ~token =
  match Parse.parse tokens with
  | exception (Parse.Error _ | Parse.Resource_exhausted) -> None
  | file -> (
      match next_token (Parse.declarations file) ~token ~after:None with
      | None -> None
      | Some next ->
          let rec later index =
            index < Lex.count tokens
            && (fixity tokens index || later (index + 1))
          in
          if later next then None
          else
            (* The start of the next declaration's line. *)
            let text = Source.bytes (Lex.source tokens) in
            let rec line offset =
              if
                offset > 0
                && (text.[offset - 1] = ' ' || text.[offset - 1] = '\t')
              then line (offset - 1)
              else offset
            in
            Some (line (Lex.token tokens next).#start))
