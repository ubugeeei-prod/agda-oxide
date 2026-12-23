(* Declarations that contain names and expressions but no other declaration. *)

type names = {
  reversed : int list;
  irrelevant : bool;
  visibility : Concrete.visibility;
}

(* [x y], [.x], [{x}], and [{{x}}]: the names a signature declares. A dotted
   name declares an irrelevant field or definition. Braces declare hidden and
   instance fields. *)
let rec declared_name names (atom : Concrete.expr) =
  match atom.form with
  | Ident when atom.first = atom.last ->
      { names with reversed = atom.first :: names.reversed }
  | Underscore -> { names with reversed = atom.first :: names.reversed }
  | Dot ({ form = Ident | Braces _ | Double_braces _; _ } as inner) ->
      declared_name { names with irrelevant = true } inner
  | Braces inner -> declared_names { names with visibility = Implicit } inner
  | Double_braces inner ->
      declared_names { names with visibility = Instance } inner
  | _ -> Cursor.fail_at atom.first "expected a declared name"

and declared_names names (expr : Concrete.expr) =
  match expr.form with
  | Raw_app atoms -> List.fold_left declared_name names atoms
  | _ -> declared_name names expr

(* [lhs : A], whose colon has been read. *)
let signature cursor first lhs ~erasure ~tactic : Concrete.declaration =
  let { reversed; irrelevant; visibility } =
    declared_names
      { reversed = []; irrelevant = false; visibility = Explicit }
      lhs
  in
  let names = List.rev reversed in
  let type_ = Grammar.expression cursor in
  {
    token = first;
    decl = Signature { names; type_; irrelevant; visibility; erasure; tactic };
  }

let[@tail_mod_cons] rec unqualified_names cursor =
  if Cursor.kind cursor <> Lex.Name then []
  else
    let name = Cursor.take cursor in
    name :: unqualified_names cursor

let nonempty_names cursor ~missing =
  let names = unqualified_names cursor in
  if names = [] then Cursor.fail cursor missing;
  names

(* [infixr 5 _∷_ _++_]. *)
let fixity cursor first associativity : Concrete.declaration =
  ignore (Cursor.take cursor);
  let level = Cursor.fixity_level cursor first in
  let names = nonempty_names cursor ~missing:"expected an operator name" in
  { token = first; decl = Fixity { associativity; level; names } }

(* [unfolding f M.g]. An explicit empty list names no additional opaque
   blocks. *)
let unfolding cursor first : Concrete.declaration =
  ignore (Cursor.take cursor);
  let names = ref [] in
  while Cursor.kind cursor = Lex.Name do
    names := Grammar.qualified_name cursor :: !names
  done;
  { token = first; decl = Unfolding (List.rev !names) }

(* [D constructor c₁ c₂] in [unquoteDecl data]. *)
let datatype_names cursor =
  if Cursor.kind cursor <> Lex.Name then
    Cursor.fail cursor "expected a datatype name";
  let name = Cursor.take cursor in
  if Cursor.accept_keyword cursor "constructor" then
    name :: unqualified_names cursor
  else [ name ]

(* [unquoteDecl x y = e], [unquoteDef x = e], or
   [unquoteDecl data D constructor c₁ c₂ = e]. *)
let unquote cursor first : Concrete.declaration =
  let is_definition = Cursor.word cursor "unquoteDef" in
  ignore (Cursor.take cursor);
  let kind : Concrete.unquote =
    if is_definition then Unquote_def
    else if Cursor.accept_keyword cursor "data" then Unquote_data
    else Unquote_decl
  in
  let names =
    match kind with
    | Unquote_data -> datatype_names cursor
    | Unquote_decl | Unquote_def ->
        nonempty_names cursor ~missing:"expected a name to define"
  in
  Cursor.expect cursor Lex.Equals;
  let value = Grammar.expression cursor in
  { token = first; decl = Unquote { kind; names; value } }
