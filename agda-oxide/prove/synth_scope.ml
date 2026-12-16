module Expr = Synth_expr

(* Names in scope as a proof search reads and writes them. *)

(* A definition in scope: its name, and how many outer slots of the context
   it takes as module parameters. *)
type global = { name : string; id : int; prefix : int }

(* A name Agda prints and reads back as itself. *)
(* Words that the lexer reads as keywords, which a scope can still bind,
   as the unnamed constructor of a record. *)
let keywords =
  [
    "abstract";
    "codata";
    "coinductive";
    "constructor";
    "data";
    "do";
    "eta-equality";
    "field";
    "forall";
    "hiding";
    "import";
    "in";
    "inductive";
    "infix";
    "infixl";
    "infixr";
    "instance";
    "interleaved";
    "let";
    "macro";
    "module";
    "mutual";
    "no-eta-equality";
    "opaque";
    "open";
    "overlap";
    "pattern";
    "postulate";
    "primitive";
    "private";
    "public";
    "quote";
    "quoteTerm";
    "record";
    "renaming";
    "rewrite";
    "syntax";
    "tactic";
    "to";
    "unfolding";
    "unquote";
    "unquoteDecl";
    "unquoteDef";
    "using";
    "variable";
    "where";
    "with";
  ]

let renderable name =
  name <> "" && name <> "_"
  && (not (String.contains name ' '))
  && (not (String.contains name '.'))
  && not (List.exists (String.equal name) keywords)

(* Names in scope, and the names one module deep, such as a record's
   fields [_∧_.fst] where only the record module is in scope. A shorter
   spelling wins, so an unqualified name is preferred. *)
let index_scope scope =
  let names = Hashtbl.create 256 and taken = Hashtbl.create 256 in
  let add id name prefix =
    match Hashtbl.find_opt names id with
    | Some (known : global)
      when String.length known.name < String.length name
           || String.length known.name = String.length name
              && String.compare known.name name <= 0 ->
        ()
    | _ -> Hashtbl.replace names id { name; id; prefix }
  in
  let entries qualifier scope =
    Scope.fold_names scope () (fun name entry () ->
        if renderable name then
          let spelled = qualifier ^ name in
          match entry.Scope.entity with
          | Session.Global { id; prefix; _ } -> add id spelled prefix
          | Session.Constructors uses ->
              List.iter
                (fun (use : Session.scoped_constructor) ->
                  add use.constructor spelled 0)
                uses
          | _ -> ())
  in
  Scope.fold_names scope () (fun name _ () -> Hashtbl.replace taken name ());
  entries "" scope;
  Scope.fold_modules scope () (fun name contents () ->
      if renderable name then entries (name ^ ".") contents);
  (names, taken)

(* The visibilities of a type's leading binders, read from its syntax. *)
let rec visibilities = function
  | Term.Pi (binder, _, body) -> binder.Term.visibility :: visibilities body
  | _ -> []

let visibility = function
  | Term.Explicit -> Expr.Explicit
  | Term.Implicit -> Expr.Implicit
  | Term.Instance -> Expr.Instance

(* Whether the innermost binding of [name] is at [index]. *)
let resolves names index name =
  let rec go position = function
    | [] -> false
    | here :: rest ->
        if String.equal here name then position = index
        else go (position + 1) rest
  in
  renderable name && go 0 names

let global_usable names (global : global) =
  not (List.exists (String.equal global.name) names)

let fresh taken names (binder : Term.binder) =
  let free name =
    renderable name
    && (not (Hashtbl.mem taken name))
    && not (List.exists (String.equal name) names)
  in
  if free binder.name then binder.name
  else
    let bases = [ "x"; "y"; "z"; "w" ] in
    match List.find_opt free bases with
    | Some name -> name
    | None ->
        let rec numbered n =
          let name = "x" ^ string_of_int n in
          if free name then name else numbered (n + 1)
        in
        numbered 1
