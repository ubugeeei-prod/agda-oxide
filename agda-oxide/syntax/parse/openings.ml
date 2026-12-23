(* Declarations that bring the members of another module into scope. *)

let module_name cursor =
  if Cursor.kind cursor = Lex.Name then Grammar.qualified_name cursor
  else Cursor.fail cursor "expected a module name"

(* [M e using (x)] after an [open]. *)
let opened_module cursor first : Concrete.declaration =
  let name = module_name cursor in
  let arguments = Grammar.module_arguments cursor in
  let directive = Directives.directive cursor in
  { token = first; decl = Open { name; arguments; directive } }

type import_arguments = {
  arguments : Concrete.expr list;
  has_alias_clause : bool;
  alias : int option;  (** absent also in the clause [as _] *)
}

(* Only imports interpret a final pair of atoms [as M] as an alias.
   Earlier occurrences and a trailing [as] are ordinary arguments. *)
let import_arguments (cursor : Cursor.cursor) =
  match Grammar.reversed_module_arguments ~import:true cursor with
  | reversed when Cursor.word cursor "as" ->
      ignore (Cursor.take cursor);
      let target = Cursor.take cursor in
      let alias =
        if Lex.kind cursor.tokens target = Lex.Underscore then None
        else Some target
      in
      { arguments = List.rev reversed; has_alias_clause = true; alias }
  | target :: { form = Ident; first; last } :: reversed
    when first = last && Lex.matches cursor.tokens first "as" ->
      let alias =
        match target.form with
        | Ident when target.first = target.last -> Some target.first
        | Underscore -> None
        | _ -> Cursor.fail_at target.first "expected a module alias"
      in
      { arguments = List.rev reversed; has_alias_clause = true; alias }
  | reversed ->
      { arguments = List.rev reversed; has_alias_clause = false; alias = None }

(* [import M e as N using (x)], whose keyword [import] is next. The declaration
   starts at [first], which is an [open] when [opened]. *)
let import (cursor : Cursor.cursor) first ~opened : Concrete.declaration =
  cursor.has_imports_or_pragmas <- true;
  let import_keyword = Cursor.take cursor in
  let name = module_name cursor in
  let { arguments; has_alias_clause; alias } = import_arguments cursor in
  let directive = Directives.directive cursor in
  (* Agda desugars application to an import starting at [import]. The
     range of an unapplied import with [as] starts at the module name. *)
  let import_start =
    if arguments <> [] then import_keyword
    else if has_alias_clause then name.first
    else first
  in
  {
    token = first;
    decl = Import { import_start; opened; name; arguments; alias; directive };
  }
