(* Agda's nicifier and fixity pass read each block of declarations before
   checking it: a module body, a where block, a let block. Their warnings
   depend only on the syntax, so they are found by one pass over the file. *)

let empty_block (kind : Parse.block) : (Warnings.name * string) option =
  match kind with
  | Private -> Some (EmptyPrivate, "Empty private block.")
  | Abstract -> Some (EmptyAbstract, "Empty abstract block.")
  | Instance_block -> Some (EmptyInstance, "Empty instance block.")
  | Mutual | Interleaved -> Some (EmptyMutual, "Empty mutual block.")
  | Postulate -> Some (EmptyPostulate, "Empty postulate block.")
  | Primitive -> Some (EmptyPrimitive, "Empty primitive block.")
  | Variable -> Some (EmptyGeneralize, "Empty variable block.")
  | Field -> Some (EmptyField, "Empty field block.")
  | Macro -> Some (EmptyMacro, "Empty macro block.")
  | Opaque | Overlap -> None

(* Agda's [mkPrivate] changes something: the block declares a name that is
   not already private. A nested private block has made its names private. *)
let rec privatizes (declarations : Parse.declaration list) =
  List.exists
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Signature _ | Module _ | Module_alias _ | Pattern_synonym _ | Unquote _
        ->
          true
      | Data { signature; _ } | Record { signature; _ } -> signature <> None
      (* A definition by clauses alone declares its name. *)
      | Clause _ -> true
      | Block (Private, _) -> false
      | Block ((Postulate | Primitive | Variable | Field), inner) -> inner <> []
      | Block (_, inner) -> privatizes inner
      | _ -> false)
    declarations

(* Agda's [mkAbstract] changes something: a definition by clauses or of a
   datatype or record that is not abstract yet, or a where block, which
   inherits the abstract mode. *)
let rec abstracts ~already (declarations : Parse.declaration list) =
  List.exists
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Clause { where_; _ } -> (not already) || where_ <> None
      | Data { constructors = Some _; _ } | Record { body = Some _; _ } ->
          not already
      | Unquote _ -> true
      | Block (Abstract, inner) -> abstracts ~already:true inner
      | Block (_, inner) -> abstracts ~already inner
      | _ -> false)
    declarations

(* Agda's [mkInstance] changes something: a type signature or postulate that
   is not an instance yet, or a definition without a signature, which
   introduces its name as the standard library's [instance x = e] does. *)
let rec instantiates ~already (declarations : Parse.declaration list) =
  List.exists
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      (* A definition without a signature gets one, which becomes the
         instance. *)
      | Signature _ | Clause _ | Unquote _ -> not already
      | Block (Instance_block, inner) -> instantiates ~already:true inner
      | Block
          ( (Postulate | Mutual | Interleaved | Abstract | Private | Opaque),
            inner ) ->
          instantiates ~already inner
      | _ -> false)
    declarations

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

let unknown_fixities e declarations =
  let declared = declared e declarations in
  let unknown =
    List.sort_uniq String.compare
      (List.filter
         (fun name -> not (List.mem name declared))
         (List.map (Session.text e) (fixities declarations)))
  in
  match
    List.find_opt
      (fun name -> List.mem (Session.text e name) unknown)
      (fixities declarations)
  with
  | None -> ()
  | Some token ->
      Session.warn e token UnknownNamesInFixityDecl
        ("The following names are not declared in the same scope as their \
          syntax or fixity declaration (i.e., either not in scope at all, \
          imported from another module, or declared in a super module): "
       ^ String.concat ", " unknown)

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

(* Whether the pragma token [token] begins with the word POLARITY, read in
   place: every block looks for these pragmas, and most have none. *)
let names_polarity e token =
  let pragma = Lex.token e.Session.tokens token in
  let source = Lex.source e.tokens in
  let stop = pragma.#start + pragma.#length in
  let rec first index =
    if index < stop then
      match Source.byte source index with
      | ' ' | '\t' | '\n' | '\r' -> first (index + 1)
      | _ -> index
    else index
  in
  let word = "POLARITY" in
  let at = first (pragma.#start + 3) in
  let rec same offset =
    offset = String.length word
    || (Source.byte source (at + offset) = word.[offset] && same (offset + 1))
  in
  at + String.length word < stop && same 0

(* The POLARITY pragmas of a block, as Agda's [fixitiesAndPolarities']
   collects them: looking into mutual, abstract, private, instance, macro,
   and opaque blocks. Each is its token, the name, and the written
   polarities. *)
let rec polarity_pragmas e (declarations : Parse.declaration list) =
  List.concat_map
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Pragma when not (names_polarity e declaration.token) -> []
      | Pragma -> (
          match pragma_words e declaration.token with
          | [ "POLARITY" ] ->
              Session.fail e declaration.token "a POLARITY pragma needs a name"
          | "POLARITY" :: name :: words -> [ (declaration.token, name, words) ]
          | _ -> [])
      | Block
          ( ( Mutual | Interleaved | Abstract | Private | Instance_block | Macro
            | Opaque ),
            inner ) ->
          polarity_pragmas e inner
      | _ -> [])
    declarations

(* Agda's [parsePolarity]; an unknown word was reported and reads as [*]. *)
let occurrence_of_word = function
  | "_" -> Session.Unused
  | "++" -> Session.Strict_pos
  | "+" -> Session.Just_pos
  | "-" -> Session.Just_neg
  | _ -> Session.Mixed

(* What the POLARITY pragmas of a block declare, Agda's [Polarities]: the
   occurrences given for each name the block declares. A pragma without
   polarities declares nothing. *)
let polarities e declarations =
  match polarity_pragmas e declarations with
  | [] -> Session.Names.of_list []
  | pragmas ->
      let declared = declared e declarations in
      List.fold_left
        (fun polarities (_, name, words) ->
          if words = [] || not (List.mem name declared) then polarities
          else
            Session.Names.add name
              (List.map occurrence_of_word words)
              polarities)
        (Session.Names.of_list []) pragmas

(* Agda's checks of the POLARITY pragmas of a block: at most one for each
   name, and each for a postulate the block declares. *)
let check_polarities e declarations =
  match polarity_pragmas e declarations with
  | [] -> ()
  | pragmas ->
      List.iter
        (fun (token, _, words) ->
          if words = [] then
            Session.warn e token EmptyPolarityPragma
              "POLARITY pragma without polarities (ignored)."
          else
            List.iter
              (fun word ->
                match word with
                | "_" | "++" | "+" | "-" | "*" -> ()
                | _ ->
                    Session.warn e token UnknownPolarity
                      ("Replacing unknown polarity " ^ word ^ " by *"))
              words)
        pragmas;
      let given = List.filter (fun (_, _, words) -> words <> []) pragmas in
      let rec repeated seen = function
        | [] -> ()
        | (token, name, _) :: rest ->
            if List.mem name seen then
              Session.fail e token ("Multiple polarity pragmas for " ^ name);
            repeated (name :: seen) rest
      in
      repeated [] given;
      let declared = declared e declarations in
      let report warning message names =
        match names with
        | [] -> ()
        | (token, _, _) :: _ ->
            Session.warn e token warning
              (message ^ " "
              ^ String.concat ", "
                  (List.sort_uniq String.compare
                     (List.map (fun (_, name, _) -> name) names)))
      in
      let unknown, known =
        List.partition (fun (_, name, _) -> not (List.mem name declared)) given
      in
      report UnknownNamesInPolarityPragmas
        "The following names are not declared in the same scope as their \
         polarity pragmas (they could for instance be out of scope, imported \
         from another module, or declared in a super module):"
        unknown;
      let postulated = postulated e declarations in
      report PolarityPragmasButNotPostulates
        "Polarity pragmas have been given for the following identifiers which \
         are not postulates:"
        (List.filter (fun (_, name, _) -> not (List.mem name postulated)) known)

let iter_openings action (declarations : Parse.declaration list) =
  List.iter
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Open { directive; _ } | Import { directive; _ } ->
          action declaration directive
      | _ -> ())
    declarations

let open_or_import (declaration : Parse.declaration) =
  match declaration.decl with Import _ -> "`import'" | _ -> "`open'"

(* Where the declarations are: in what kind of where block, if any, as Agda
   inserts [private] around an anonymous one, and whether in an opaque
   block. *)
type place = { block : [ `None | `Anonymous | `Named ]; opaque : bool }

(* Agda's [notAffectedByOpaque]: a definition that is not a function, in an
   opaque block and not in a where block. *)
let not_affected e (where : place) token =
  if where.opaque && where.block = `None then
    Session.warn e token NotAffectedByOpaque
      "Only function definitions can be marked opaque. This definition will be \
       treated as transparent."

(* Agda's [interestingOpaqueDecl]: a definition by clauses. *)
let rec defines_function (declarations : Parse.declaration list) =
  List.exists
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Clause _ | Unquote _ -> true
      | Block (_, inner) -> defines_function inner
      | _ -> false)
    declarations

let rec block e ~where (declarations : Parse.declaration list) =
  List.iter (declaration e ~where) declarations;
  unknown_fixities e declarations;
  check_polarities e declarations

and declaration e ~where (d : Parse.declaration) =
  let token = d.token in
  match d.decl with
  | Block (kind, []) ->
      Option.iter
        (fun (warning, message) -> Session.warn e token warning message)
        (empty_block kind)
  | Block (kind, inner) -> (
      (* The nicifier treats a block's contents before the block. *)
      let where =
        if kind = Opaque then { where with opaque = true } else where
      in
      List.iter (declaration e ~where) inner;
      match kind with
      | Private ->
          iter_openings
            (fun _ directive ->
              Option.iter
                (fun public_token ->
                  Session.warn e public_token OpenImportPrivate
                    "`private' does not have any effect on `open public' so \
                     better place this statement outside of the private block")
                (List.nth_opt directive.public_keywords 0))
            inner;
          if where.block = `Anonymous || not (privatizes inner) then
            Session.warn e token UselessPrivate
              "Using private here has no effect. Private applies only to \
               declarations that introduce new identifiers into the module, \
               like type signatures and data, record, and module declarations."
      | Abstract ->
          iter_openings
            (fun (inner : Parse.declaration) _ ->
              Session.warn e inner.token OpenImportAbstract
                ("`abstract' does not have any effect on "
               ^ open_or_import inner
               ^ " so better place this statement outside of the abstract block"
                ))
            inner;
          if not (abstracts ~already:false inner) then
            Session.warn e token UselessAbstract
              "Using abstract here has no effect. Abstract applies to only \
               definitions like data definitions, record type definitions and \
               function clauses."
      | Instance_block ->
          (* In a record, [instance constructor c] is a directive. *)
          let directive (inner : Parse.declaration) =
            match inner.decl with
            | Record_constructor _ | Record_directive _ -> true
            | _ -> false
          in
          if
            (not (List.exists directive inner))
            && not (instantiates ~already:false inner)
          then
            Session.warn e token UselessInstance
              "Using instance here has no effect. Instance applies only to \
               declarations that introduce new identifiers into the module, \
               like type signatures and axioms."
      | Opaque ->
          if not (defines_function inner) then
            Session.warn e token UselessOpaque
              "This `opaque` block has no effect."
      | Primitive ->
          List.iter
            (fun (inner : Parse.declaration) ->
              not_affected e where inner.token)
            inner
      | Variable ->
          List.iter
            (fun (inner : Parse.declaration) ->
              match inner.decl with
              | Signature { visibility = Implicit; names; _ } ->
                  List.iter
                    (fun name ->
                      Session.warn e name HiddenGeneralize
                        "Declaring a variable as hidden has no effect in a \
                         variable block. Generalization never introduces \
                         visible arguments.")
                    names
              | _ -> ())
            inner
      | _ -> ())
  | _ -> nested e ~where d

(* The blocks that a declaration holds of its own. *)
and nested e ~where (declaration : Parse.declaration) =
  (* Ordinary definitions survive as record module members and register
     under the module telescope. Their checked result types decide these
     warnings. Directives and field blocks have separate semantics. *)
  let ordinary_member (member : Parse.declaration) =
    match member.decl with
    | Signature _ | Clause _ | Pragma -> true
    | _ -> false
  in
  let instances (declarations : Parse.declaration list) =
    List.iter
      (fun (inner : Parse.declaration) ->
        match inner.decl with
        (* Records registers the constructor after its fields are checked.
           Its actual telescope determines explicit-argument warnings. *)
        | Block (Instance_block, [ { decl = Record_constructor _; _ } ]) -> ()
        | Block (Instance_block, [ { decl = Block (Opaque, members); _ } ])
          when List.for_all ordinary_member members ->
            ()
        | Block (Instance_block, members)
          when List.for_all ordinary_member members ->
            ()
        | Block (Instance_block, _) ->
            Session.undecided e inner.token InstanceWithExplicitArg;
            Session.undecided e inner.token WrongInstanceDeclaration
        | _ -> ())
      declarations
  in
  match declaration.decl with
  | Data { constructors = Some constructors; params; signature; _ } ->
      not_affected e where declaration.token;
      List.iter (binding ~checked:(Option.is_some signature) e ~where) params;
      (* Datatypes registers the checked constructor type with Instances.
         The hidden parameters do not count as explicit fields. *)
      (* Agda makes an irrelevant constructor relevant with a warning. *)
      List.iter
        (fun (inner : Parse.declaration) ->
          match inner.decl with
          | Signature { irrelevant = true; _ } ->
              Session.undecided e inner.token FixingRelevance
          | _ -> ())
        constructors
  | Module { body; params; _ } ->
      not_affected e where declaration.token;
      List.iter (binding ~checked:true e ~where) params;
      (* Private names in the module have their own scope, even when the
         module itself is local to an anonymous where block. *)
      let block_kind =
        if where.block = `Anonymous then `Named else where.block
      in
      block e ~where:{ where with block = block_kind } body
  | Module_alias { params; _ } -> List.iter (binding e ~where) params
  | Record { body = Some body; params; signature; _ } ->
      not_affected e where declaration.token;
      instances body;
      List.iter (binding ~checked:(Option.is_some signature) e ~where) params;
      block e ~where body
  | Clause clause -> (
      expression e ~where clause.lhs;
      List.iter (expression e ~where) clause.rewrites;
      List.iter
        (fun (with_ : Parse.with_expr) -> expression e ~where with_.expression)
        clause.withs;
      Option.iter (expression e ~where) clause.rhs;
      match clause.where_ with
      | None -> ()
      | Some (Local_where []) | Some (Named_where { body = []; _ }) ->
          Session.warn e declaration.token EmptyWhere
            "Empty `where' block (ignored)"
      | Some (Local_where body) ->
          block e ~where:{ where with block = `Anonymous } body
      | Some (Named_where { body; _ }) ->
          block e ~where:{ where with block = `Named } body)
  | Signature { type_; _ } -> expression e ~where type_
  | _ -> ()

(* Agda checks the type of every typed instance binder. agx checks it in
   function types and parameter telescopes and refuses undecided cases. *)
and binding ?(checked = false) e ~where (binding : Parse.binding) =
  (match binding.local with
  | Some (Local_let (_, declarations)) -> block e ~where declarations
  | Some (Local_open _) | None -> ());
  (match (binding.visibility, binding.type_) with
  | Instance, Some type_ when not checked ->
      Session.undecided e type_.first InstanceArgWithExplicitArg;
      Session.undecided e type_.first InstanceNoOutputTypeName
  | _ -> ());
  Option.iter (expression e ~where) binding.type_

(* Let blocks in expressions are blocks of their own. *)
and expression e ~where (expr : Parse.expr) =
  let expression = expression e ~where in
  match expr.form with
  | Let (declarations, body) ->
      block e ~where declarations;
      expression body
  | Raw_app exprs | Idiom exprs -> List.iter expression exprs
  | Html root -> List.iter expression (Parse.html_splices root)
  | Paren inner
  | Braces inner
  | Double_braces inner
  | Named (_, inner)
  | Dot inner
  | As (_, inner) ->
      expression inner
  | Lambda (bindings, body) ->
      List.iter (binding e ~where) bindings;
      expression body
  | Pi (bindings, body) ->
      List.iter (binding ~checked:true e ~where) bindings;
      expression body
  | Arrow (domain, codomain)
  | Erased_arrow (_, domain, codomain)
  | Equal (domain, codomain) ->
      expression domain;
      expression codomain
  | Ext_lambda (_, clauses) ->
      List.iter
        (fun (clause : Parse.lam_clause) ->
          List.iter expression clause.patterns;
          Option.iter expression clause.body)
        clauses
  | Record_expr fields -> List.iter (fun (_, value) -> expression value) fields
  | Record_update (record, fields) ->
      expression record;
      List.iter (fun (_, value) -> expression value) fields
  | Record_from_modules (fields, modules) ->
      (* Head_records checks explicit fields against the chosen record
         before filling missing entries from the module scopes. *)
      List.iter
        (fun (entry : Parse.module_assignment) ->
          List.iter expression entry.arguments)
        modules;
      List.iter (fun (_, value) -> expression value) fields
  | Do (statements, last) | Do_continuation (statements, last) -> (
      List.iter
        (function
          | Parse.Do_then value -> expression value
          | Do_let (_, declarations) -> block e ~where declarations
          | Do_bind { value; _ } -> expression value
          | Do_match { pattern; value; alternatives; _ } ->
              expression pattern;
              expression value;
              List.iter
                (fun (clause : Parse.lam_clause) ->
                  List.iter expression clause.patterns;
                  Option.iter expression clause.body)
                alternatives)
        statements;
      match last with
      | Do_result result -> expression result
      | Do_absurd { pattern; value; _ } ->
          expression pattern;
          expression value)
  | Ident | Literal | Question | Underscore | Absurd_lambda _ | Absurd
  | Ellipsis | Quote | Float | Generated _ ->
      ()

let check e (file : Parse.t) =
  List.iter
    (function
      | Parse.Repeated_erasure token ->
          Session.warn e token MultipleAttributes
            "Multiple erasure attributes (ignored)."
      | Parse.Absurd_attribute token ->
          Session.warn e token UnsupportedAttribute
            "Attributes are not supported here.")
    file.ignored_attributes;
  let where = { block = `None; opaque = false } in
  Option.iter
    (fun (_, params) ->
      List.iter
        (fun (param : Parse.binding) ->
          if Option.is_some param.local then binding e ~where param)
        params)
    (Parse.header file);
  block e ~where (Parse.preamble file @ Parse.declarations file)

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
let clause_without_signature e (file : Parse.t) =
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
