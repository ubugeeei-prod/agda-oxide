(* The names that a block of declarations mentions in its own scope, read from
   the syntax alone. *)

(* A pragma token is [{-#], its words, and [#-}]. *)
let pragma_words e token =
  let text = Session.text e token in
  String.sub text 3 (String.length text - 6)
  |> String.map (function '\n' | '\r' | '\t' -> ' ' | c -> c)
  |> String.split_on_char ' '
  |> List.filter (fun word -> word <> "")

(* Agda's [declaredNames]: the names a block declares in its own scope. *)
let rec declared e (declarations : Parse.declaration list) =
  List.concat_map
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Signature { names; _ } -> List.map (Session.text e) names
      | Unquote { names; _ } -> List.map (Session.text e) names
      | Clause
          { lhs = { form = Ident; first; _ }; rewrites = []; withs = []; _ } ->
          [ Session.text e first ]
      (* Without a type, [data D where] and [record R where] complete an
         earlier signature and declare only their constructors. *)
      | Data { name; constructors; signature; _ } ->
          let constructors =
            declared e (Option.value constructors ~default:[])
          in
          if signature = None then constructors
          else Session.text e name :: constructors
      | Record { name; body; signature; _ } ->
          (if signature = None then [] else [ Session.text e name ])
          @ List.filter_map
              (fun (inner : Parse.declaration) ->
                match inner.decl with
                | Record_constructor constructor ->
                    Some (Session.text e constructor)
                | _ -> None)
              (Option.value body ~default:[])
      | Pattern_synonym { name; _ } -> [ Session.text e name ]
      | Block (_, inner) -> declared e inner
      | Pragma -> (
          match pragma_words e declaration.token with
          | [ "BUILTIN"; builtin; name ]
            when Warnings.builtin_declares_identifier builtin ->
              [ name ]
          | _ -> [])
      | _ -> [])
    declarations

(* Agda's [fixitiesAndPolarities']: the fixity and syntax declarations of a
   block, looking into keyword blocks. *)
let rec fixities (declarations : Parse.declaration list) =
  List.concat_map
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Fixity { names; _ } -> names
      | Syntax { name; _ } -> [ name ]
      | Block (_, inner) -> fixities inner
      | _ -> [])
    declarations

(* The names a block declares in its [postulate] blocks: Agda's
   [_postulates] of [DeclaredNames]. *)
let rec postulated e (declarations : Parse.declaration list) =
  List.concat_map
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Block (Postulate, inner) -> declared e inner
      | Block (_, inner) -> postulated e inner
      | _ -> [])
    declarations
