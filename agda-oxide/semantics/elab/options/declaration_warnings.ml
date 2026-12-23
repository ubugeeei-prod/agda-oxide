(* Agda's nicifier and fixity pass read each block of declarations before
   checking it: a module body, a where block, a let block. Their warnings
   depend only on the syntax, so they are found by one pass over the file. *)

module BlockNames = Block_names
module PolarityPragmas = Polarity_pragmas
module MissingSignatures = Missing_signatures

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

let pragma_words = BlockNames.pragma_words
let polarities = PolarityPragmas.polarities
let clause_without_signature = MissingSignatures.first_clause

let unknown_fixities e declarations =
  let declared = BlockNames.declared e declarations in
  let undeclared token = not (List.mem (Session.text e token) declared) in
  match List.filter undeclared (BlockNames.fixities declarations) with
  | [] -> ()
  | first :: _ as unknown ->
      let names = List.map (Session.text e) unknown in
      Session.warn e first UnknownNamesInFixityDecl
        ("The following names are not declared in the same scope as their \
          syntax or fixity declaration (i.e., either not in scope at all, \
          imported from another module, or declared in a super module): "
        ^ String.concat ", " (List.sort_uniq String.compare names))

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

let useless_private e (where : place) token inner =
  iter_openings
    (fun _ directive ->
      match directive.public_keywords with
      | [] -> ()
      | public_token :: _ ->
          Session.warn e public_token OpenImportPrivate
            "`private' does not have any effect on `open public' so better \
             place this statement outside of the private block")
    inner;
  if where.block = `Anonymous || not (privatizes inner) then
    Session.warn e token UselessPrivate
      "Using private here has no effect. Private applies only to declarations \
       that introduce new identifiers into the module, like type signatures \
       and data, record, and module declarations."

let useless_abstract e token inner =
  iter_openings
    (fun (opening : Parse.declaration) _ ->
      Session.warn e opening.token OpenImportAbstract
        ("`abstract' does not have any effect on " ^ open_or_import opening
       ^ " so better place this statement outside of the abstract block"))
    inner;
  if not (abstracts ~already:false inner) then
    Session.warn e token UselessAbstract
      "Using abstract here has no effect. Abstract applies to only definitions \
       like data definitions, record type definitions and function clauses."

let useless_instance e token inner =
  (* In a record, [instance constructor c] is a directive. *)
  let directive (declaration : Parse.declaration) =
    match declaration.decl with
    | Record_constructor _ | Record_directive _ -> true
    | _ -> false
  in
  if not (List.exists directive inner || instantiates ~already:false inner) then
    Session.warn e token UselessInstance
      "Using instance here has no effect. Instance applies only to \
       declarations that introduce new identifiers into the module, like type \
       signatures and axioms."

let hidden_variable e (declaration : Parse.declaration) =
  match declaration.decl with
  | Signature { visibility = Implicit; names; _ } ->
      List.iter
        (fun name ->
          Session.warn e name HiddenGeneralize
            "Declaring a variable as hidden has no effect in a variable block. \
             Generalization never introduces visible arguments.")
        names
  | _ -> ()

(* The warnings for what a keyword block does not change. *)
let block_effect e ~where token (kind : Parse.block) inner =
  match kind with
  | Private -> useless_private e where token inner
  | Abstract -> useless_abstract e token inner
  | Instance_block -> useless_instance e token inner
  | Opaque ->
      if not (defines_function inner) then
        Session.warn e token UselessOpaque "This `opaque` block has no effect."
  | Primitive ->
      List.iter
        (fun (declaration : Parse.declaration) ->
          not_affected e where declaration.token)
        inner
  | Variable -> List.iter (hidden_variable e) inner
  | _ -> ()

(* Ordinary definitions survive as record module members and register
   under the module telescope. Their checked result types decide these
   warnings. Directives and field blocks have separate semantics. *)
let ordinary_member (member : Parse.declaration) =
  match member.decl with Signature _ | Clause _ | Pragma -> true | _ -> false

(* The instance blocks of a record body whose warnings are not decided. *)
let record_instance e (declaration : Parse.declaration) =
  match declaration.decl with
  (* Records registers the constructor after its fields are checked.
     Its actual telescope determines explicit-argument warnings. *)
  | Block (Instance_block, [ { decl = Record_constructor _; _ } ]) -> ()
  | Block (Instance_block, [ { decl = Block (Opaque, members); _ } ])
    when List.for_all ordinary_member members ->
      ()
  | Block (Instance_block, members) when List.for_all ordinary_member members ->
      ()
  | Block (Instance_block, _) ->
      Session.undecided e declaration.token InstanceWithExplicitArg;
      Session.undecided e declaration.token WrongInstanceDeclaration
  | _ -> ()

let rec block e ~where (declarations : Parse.declaration list) =
  List.iter (declaration e ~where) declarations;
  unknown_fixities e declarations;
  PolarityPragmas.check e declarations

and declaration e ~where (d : Parse.declaration) =
  let token = d.token in
  match d.decl with
  | Block (kind, []) ->
      Option.iter
        (fun (warning, message) -> Session.warn e token warning message)
        (empty_block kind)
  | Block (kind, inner) ->
      (* The nicifier treats a block's contents before the block. *)
      let where = { where with opaque = where.opaque || kind = Opaque } in
      List.iter (declaration e ~where) inner;
      block_effect e ~where token kind inner
  | _ -> nested e ~where d

(* The blocks that a declaration holds of its own. *)
and nested e ~where (declaration : Parse.declaration) =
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
      List.iter (record_instance e) body;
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
  let assigned fields = List.iter (fun (_, value) -> expression value) fields in
  let lambda_clauses clauses =
    List.iter
      (fun (clause : Parse.lam_clause) ->
        List.iter expression clause.patterns;
        Option.iter expression clause.body)
      clauses
  in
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
  | Ext_lambda (_, clauses) -> lambda_clauses clauses
  | Record_expr fields -> assigned fields
  | Record_update (record, fields) ->
      expression record;
      assigned fields
  | Record_from_modules (fields, modules) ->
      (* Head_records checks explicit fields against the chosen record
         before filling missing entries from the module scopes. *)
      List.iter
        (fun (entry : Parse.module_assignment) ->
          List.iter expression entry.arguments)
        modules;
      assigned fields
  | Do (statements, last) | Do_continuation (statements, last) -> (
      List.iter
        (function
          | Parse.Do_then value -> expression value
          | Do_let (_, declarations) -> block e ~where declarations
          | Do_bind { value; _ } -> expression value
          | Do_match { pattern; value; alternatives; _ } ->
              expression pattern;
              expression value;
              lambda_clauses alternatives)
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
