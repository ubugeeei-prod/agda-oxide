(* Agda's nicifier gives a clause to a signature of its block when the
   clause could be a call of that name ([couldBeFunClauseOf]): its pattern
   mentions the name or a part of it. A clause given to no signature whose
   left-hand side is not a single name is a [MissingTypeSignature] error of
   the scope checker, which reads the whole file before any declaration is
   type-checked. Find the first such clause, so that the error comes before
   the type errors of earlier declarations.

   The search errs towards finding nothing. A clause is reported only when
   no name on its left-hand side is a part of any name the file declares
   outside a datatype's constructors, in whatever block, including the
   notation of a [syntax] declaration. Clauses in expressions, such as those
   of a let, are not examined: a let can define a function without a
   signature. The result only renames an earlier error of the file, so a
   clause found wrongly cannot reject a file. The search spends no steps:
   it is linear in the syntax and runs after the budget has been spent. *)
let first_clause e (file : Parse.t) =
  let declared = ref (Session.Spellings.of_list []) in
  let declare token =
    let spelling = Session.text e token in
    declared :=
      List.fold_left
        (fun declared part ->
          if part = "" then declared else Session.Spellings.add part declared)
        (Session.Spellings.add spelling !declared)
        (String.split_on_char '_' spelling)
  in
  let clauses = ref [] in
  let rec visit (declarations : Parse.declaration list) =
    List.iter
      (fun (declaration : Parse.declaration) ->
        match declaration.decl with
        | Signature { names; _ } -> List.iter declare names
        | Clause clause ->
            clauses := clause :: !clauses;
            Option.iter
              (function
                | Parse.Local_where body | Parse.Named_where { body; _ } ->
                    visit body)
              clause.where_
        | Data { name; _ } -> declare name
        | Record { name; body; _ } ->
            declare name;
            Option.iter visit body
        | Record_constructor name | Pattern_synonym { name; _ } -> declare name
        | Unquote { names; _ } -> List.iter declare names
        | Module { body; _ } -> visit body
        | Block (_, inner) -> visit inner
        (* A clause can be written in the notation of a [syntax]
           declaration. *)
        | Syntax { name; notation; _ } ->
            declare name;
            List.iter declare notation
        | Record_directive _ | Fixity _ | Import _ | Open _ | Module_alias _
        | Pragma | Unfolding _ ->
            ())
      declarations
  in
  visit (Parse.preamble file @ Parse.declarations file);
  let mentions_declared (lhs : Parse.expr) =
    let rec scan token =
      token <= lhs.last
      && (Lex.kind e.tokens token = Lex.Name
          && Session.Spellings.mem (Session.text e token) !declared
         || scan (token + 1))
    in
    scan lhs.first
  in
  List.fold_left
    (fun (found : Parse.clause option) (clause : Parse.clause) ->
      match clause.lhs.form with
      | Parse.Raw_app ({ form = Parse.Ident; _ } :: _ :: _)
        when not (mentions_declared clause.lhs) -> (
          match found with
          | Some earlier when earlier.lhs.first < clause.lhs.first -> found
          | _ -> Some clause)
      | _ -> found)
    None !clauses
