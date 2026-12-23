(* The marks that the checker decides at their own position. A mark is a token
   that can raise a warning somewhere, such as an at-sign or the bar before a
   with-pattern. The parsed declarations tell which ones are known to raise
   none, or are checked elsewhere. *)

type t = { tokens : Lex.t; checked : Bytes.t }

let mark t token = Bytes.set t.checked token '\001'

let is_checked t token =
  token < Bytes.length t.checked && Bytes.get t.checked token = '\001'

let mark_between t ~first ~last kind =
  for token = first to last do
    if Lex.kind t.tokens token = kind then mark t token
  done

let mark_first t seen token =
  if not !seen then mark t token;
  seen := true

(* {2 Types} *)

(* A single parsed quantity on a signature binder or a field is
   neither an as-pattern nor an ignored or unknown attribute. *)
let quantity t (annotation : Parse.erasure) = mark t annotation.at
let quantities t erasure = Option.iter (quantity t) erasure

(* The parser separated [name] from the pattern that starts at [pattern].
   Only the separating at-sign belongs to this binding. *)
let as_pattern t name ~pattern =
  mark_between t ~first:(name + 1) ~last:(pattern - 1) Lex.At

let rec parameter t (binding : Parse.binding) =
  match binding with
  | { type_; pattern = None; tactic = None; erasure; _ } ->
      quantities t erasure;
      Option.iter (signature t) type_
  | {
   names = [ name ];
   type_ = Some _;
   pattern = Some { form = Paren _; first; _ };
   tactic = None;
   _;
  } ->
      as_pattern t name ~pattern:first
  | _ -> ()

and signature t (type_ : Parse.expr) =
  match type_.form with
  | Pi (parameters, body) ->
      List.iter (pi_parameter t) parameters;
      signature t body
  | Erased_arrow (erasure, domain, body) ->
      quantity t erasure;
      signature t domain;
      signature t body
  | Arrow (domain, body) ->
      signature t domain;
      signature t body
  | Absurd_lambda Explicit ->
      (* An absurd lambda has no clause body of its own. Mark just
         the parentheses and leave emptiness to the lambda checker. *)
      mark_between t ~first:type_.first ~last:type_.last Lex.Left_paren
  | Paren inner -> signature t inner
  | Raw_app arguments -> List.iter (signature t) arguments
  | _ -> ()

(* The parser retains the leading at-sign of a tactic separately
   from its arguments. Only a hidden Pi binder uses that tactic. *)
and pi_parameter t (binding : Parse.binding) =
  match binding with
  | {
   visibility = Implicit;
   type_ = Some domain;
   tactic = Some tactic;
   pattern = None;
   erasure = None;
   irrelevant = false;
   _;
  } ->
      mark t tactic.first;
      signature t domain
  | _ -> parameter t binding

(* {2 Clauses} *)

(* The bar before [token], if only trivia separates them. *)
let rec bar_before t token =
  let previous = token - 1 in
  if previous >= 0 then
    match Lex.kind t.tokens previous with
    | Bar -> mark t previous
    | kind when Lex.is_trivia kind -> bar_before t previous
    | _ -> ()

let explicit_pattern t (argument : Parse.expr) =
  match argument.form with
  | As (name, { form = Paren _; first; _ }) -> as_pattern t name ~pattern:first
  | _ -> ()

(* A parsed explicit as-pattern is not an attribute. The pattern checker
   resolves the name in the clause's scope. A named hidden argument can bind
   the whole pattern too. Inspect only parsed clause patterns, leaving dot
   expressions alone. *)
let rec clause_pattern t (argument : Parse.expr) =
  match argument.form with
  | Braces { form = Named (_, pattern); _ } -> explicit_pattern t pattern
  | Paren inner -> application_pattern t inner
  | As (_, { form = Paren inner; _ }) ->
      explicit_pattern t argument;
      application_pattern t inner
  | _ -> ()

and application_pattern t (pattern : Parse.expr) =
  match pattern.form with
  | Raw_app ({ form = Ident; _ } :: arguments) ->
      List.iter (clause_pattern t) arguments
  | _ -> ()

(* An ellipsis inherits the parent's projection syntax. Its with-patterns
   cannot change that syntax. Separators in the parent's list of scrutinees
   also introduce no clause head. Mark only the corresponding bars. *)
let clause_head t (clause : Parse.clause) =
  let bar_before_pattern (pattern : Parse.expr) = bar_before t pattern.first in
  let bar_before_scrutinee (item : Parse.with_expr) =
    bar_before t item.expression.first
  in
  (match clause.lhs.form with
  | Raw_app (_ :: arguments) -> List.iter (clause_pattern t) arguments
  | Ellipsis -> List.iter bar_before_pattern clause.with_patterns
  | _ -> ());
  match clause.withs with
  | [] -> ()
  | _ :: rest -> List.iter bar_before_scrutinee rest

(* The patterns of a clause without a right-hand side. Emptiness still needs
   checking. *)
let rec absurd_pattern t (atom : Parse.expr) =
  match atom.form with
  | Absurd -> mark t atom.first
  | Raw_app parts -> List.iter (absurd_pattern t) parts
  | Paren inner | Braces inner | Double_braces inner | Named (_, inner) ->
      absurd_pattern t inner
  | _ -> ()

let rec right_side t (expr : Parse.expr) =
  match expr.form with
  | Absurd_lambda Explicit | Pi _ | Erased_arrow _ | Arrow _ -> signature t expr
  | Raw_app arguments -> List.iter (right_side t) arguments
  | Lambda (bindings, body) ->
      List.iter (parameter t) bindings;
      right_side t body
  | Ext_lambda (_, clauses) -> List.iter (lambda_clause t) clauses
  | Paren body -> right_side t body
  | Do (statements, Do_result body) ->
      List.iter (do_statement t) statements;
      right_side t body
  | _ -> ()

and lambda_clause t (clause : Parse.lam_clause) =
  List.iter (explicit_pattern t) clause.patterns;
  match clause.body with
  | None -> List.iter (absurd_pattern t) clause.patterns
  | Some body -> right_side t body

(* A match before a bind arrow introduces a pattern. The action
   and any fallback clauses have their own attribute positions. *)
and do_statement t = function
  | Parse.Do_match { pattern; _ } -> explicit_pattern t pattern
  | _ -> ()

let clause_body t (clause : Parse.clause) =
  match clause with
  | { lhs = { form = Ellipsis; first; last }; rhs; _ } ->
      Option.iter (right_side t) rhs;
      (* The parser has distinguished an adjacent triple from a dotted
         term. Any projection in a with-pattern still has its own token. *)
      for token = first to last do
        mark t token
      done
  | { rhs = Some body; _ } -> right_side t body
  | {
   rhs = None;
   lhs = { form = Raw_app atoms; _ };
   withs = [];
   rewrites = [];
   _;
  } ->
      List.iter (absurd_pattern t) atoms
  | _ -> ()

(* {2 Imports} *)

(* Applied opens inside records and ordinary opens both route value
   selections through Imports.select. Keep explicit module selections
   undecided, including mixed renaming lists. *)
let renamings t (directive : Parse.directive) =
  let selects_value (item : Parse.item) = not item.module_ in
  let renames_value (rename : Parse.rename) = selects_value rename.from in
  if
    List.for_all selects_value (Option.value directive.using ~default:[])
    && List.for_all renames_value directive.renaming
  then
    List.iter
      (fun (rename : Parse.rename) -> mark t rename.from.name)
      directive.renaming

let public_keywords t (directive : Parse.directive) =
  List.iter (mark t) directive.public_keywords

(* {2 Records} *)

let field t (declaration : Parse.declaration) =
  match declaration.decl with
  | Signature { type_; erasure; tactic = None; _ } ->
      quantities t erasure;
      signature t type_
  | _ -> ()

(* Mark only the first occurrence of each directive class.
   A second occurrence still triggers DuplicateRecordDirective. *)
let record t body =
  let constructor = ref false and eta = ref false and inductive = ref false in
  let member (declaration : Parse.declaration) =
    match declaration.decl with
    | Clause clause -> clause_head t clause
    (* A record method has an ordinary checked signature. Its
       domain can itself be a function with an erased argument. *)
    | Signature { type_; tactic = None; _ } -> signature t type_
    | Record_constructor _ -> mark_first t constructor declaration.token
    | Block (Instance_block, [ { decl = Record_constructor _; token; _ } ]) ->
        mark_first t constructor token
    | Record_directive token -> (
        match Lex.text t.tokens token with
        | "inductive" -> mark_first t inductive token
        | "no-eta-equality" | "eta-equality" -> mark_first t eta token
        | _ -> ())
    | Open { directive; _ } | Import { opened = true; directive; _ } ->
        (* The record module re-exports these declarations. *)
        public_keywords t directive;
        renamings t directive
    | Block (Field, fields) -> List.iter (field t) fields
    | _ -> ()
  in
  List.iter member body

(* {2 Declarations} *)

(* Whether the declarations begin with one signature and a clause for it. *)
let defines_signature t (declarations : Parse.declaration list) =
  match declarations with
  | { decl = Signature { names = [ name ]; _ }; _ }
    :: { decl = Clause clause; _ }
    :: _ ->
      String.equal (Lex.text t.tokens name) (Lex.text t.tokens clause.lhs.first)
  | _ -> false

(* Marks that depend on the next declarations. [Declaration_order] checks and
   seals the signature immediately after NON_TERMINATING. Only mark a single
   signature followed by a clause for that name. GHC value bindings are
   checked in [Pragmas]. *)
let rec adjacent ?(pragmas = true) t (declarations : Parse.declaration list) =
  match declarations with
  | [] -> ()
  | { decl = Signature { names = [ name ]; _ }; _ }
    :: ({ decl = Clause parent; _ } :: children as rest) ->
      Warning_heads.mark t.tokens
        (fun bar -> bar_before t (bar + 1))
        (Lex.text t.tokens name) parent children;
      adjacent ~pragmas t rest
  | { decl = Pragma; token } :: rest when pragmas ->
      if
        String.starts_with ~prefix:"{-# COMPILE GHC " (Lex.text t.tokens token)
        || defines_signature t rest
      then mark t token;
      adjacent t rest
  | _ :: rest -> adjacent ~pragmas t rest

let is_signature_or_clause (declaration : Parse.declaration) =
  match declaration.decl with Signature _ | Clause _ -> true | _ -> false

(* A variable signature records its quantity when declared.
   Generalization still checks its sort and each use. *)
let variable t (declaration : Parse.declaration) =
  match declaration.decl with
  | Signature { erasure; tactic = None; _ } -> quantities t erasure
  | _ -> ()

(* A simple definition gets an inferred signature. The declaration
   checker still checks its result type before registering it. *)
let declares_macro (declaration : Parse.declaration) =
  match declaration.decl with
  | Signature _ | Clause { lhs = { form = Ident; _ }; rhs = Some _; _ } -> true
  | _ -> false

(* [exports] tells whether the declaration's own scope can export. An open in
   an exporting module can re-export its names. Imports.select checks renamed
   names and their companion modules against retained exports. Separate module
   selections still need their own namespace checks. *)
let rec declaration t ~exports (item : Parse.declaration) =
  match item.decl with
  | Clause clause ->
      clause_head t clause;
      (match clause.where_ with
      | Some (Local_where body | Named_where { body; _ }) ->
          List.iter (declaration t ~exports:true) body
      | None -> ());
      clause_body t clause
  | Signature { type_; erasure; tactic; _ } ->
      if Option.is_none tactic then quantities t erasure;
      signature t type_
  | Module { erasure; params; body; _ } ->
      quantities t erasure;
      List.iter (parameter t) params;
      adjacent t body;
      (* Anonymous modules also export through their enclosing scope. *)
      List.iter (declaration t ~exports:true) body
  | Block (kind, body) -> block t ~exports item.token kind body
  | Pattern_synonym _ -> mark t item.token
  | Data { signature = Some type_; _ } -> signature t type_
  | Record { params; body; _ } ->
      List.iter (parameter t) params;
      Option.iter (record t) body
  | Import { opened = true; directive; _ } | Open { directive; _ } ->
      if exports then public_keywords t directive;
      renamings t directive
  | Module_alias { erasure; params; directive; _ } ->
      quantities t erasure;
      List.iter (parameter t) params;
      renamings t directive
  | _ -> ()

and block t ~exports token kind body =
  match kind with
  (* A module in a private block still exports its own
     members. The surrounding block does not. *)
  | Private | Instance_block -> List.iter (declaration t ~exports:false) body
  | Variable -> List.iter (variable t) body
  | Opaque ->
      adjacent ~pragmas:false t body;
      (* Opacity changes unfolding. The same checks govern quantities in
         signatures and absurd lambdas in right-hand sides. *)
      List.filter is_signature_or_clause body
      |> List.iter (declaration t ~exports)
  | Macro -> if List.exists declares_macro body then mark t token
  | _ -> ()

(* The checked marks of a file. The parser has already read the attributes at
   [relevance_attributes]. *)
let of_declarations tokens declarations relevance_attributes =
  let t = { tokens; checked = Bytes.make (Lex.count tokens) '\000' } in
  List.iter (mark t) relevance_attributes;
  adjacent t declarations;
  List.iter (declaration t ~exports:true) declarations;
  t
