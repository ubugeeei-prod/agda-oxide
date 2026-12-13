let rename_fixity cursor =
  let associativity =
    if Cursor.keyword cursor "infixl" then Some Concrete.Left
    else if Cursor.keyword cursor "infixr" then Some Concrete.Right
    else if Cursor.keyword cursor "infix" then Some Concrete.Non
    else None
  in
  match associativity with
  | None -> None
  | Some associativity ->
      let token = Cursor.take cursor in
      let level = Cursor.fixity_level cursor token in
      Some { Concrete.associativity; Concrete.level; Concrete.token }

(* One name of a directive: [x], or [module M] for the module alone. *)
let import_item cursor =
  let module_ = Cursor.accept_keyword cursor "module" in
  { Concrete.module_; Concrete.name = Cursor.name cursor }

(* A parenthesized list separated by semicolons: [(a; b; c)]. *)
let parenthesized cursor item =
  Cursor.expect cursor Lex.Left_paren;
  let items = ref [] in
  while Cursor.kind cursor <> Lex.Right_paren do
    items := item cursor :: !items;
    if Cursor.kind cursor <> Lex.Right_paren then
      Cursor.expect cursor Lex.Semicolon
  done;
  ignore (Cursor.take cursor);
  List.rev !items

(* [x to y], optionally giving [y] a fixity: [x to infixl 6 y]. *)
let rename cursor =
  let from = import_item cursor in
  Cursor.expect_word cursor "to";
  let fixity = rename_fixity cursor in
  { Concrete.from; Concrete.to_ = Cursor.name cursor; Concrete.fixity }

(* The directives after the name of a module that is opened or imported:
   any number of [using], [hiding], [renaming], and [public], in any order.
   Lists of one kind are joined in the order they are written. *)
let directive cursor =
  let using = ref None in
  let hiding = ref [] in
  let renaming = ref [] in
  let public_keyword = ref None in
  let running = ref true in
  while !running do
    if Cursor.accept_keyword cursor "using" then
      let items = parenthesized cursor import_item in
      using := Some (Option.value !using ~default:[] @ items)
    else if Cursor.accept_keyword cursor "hiding" then
      hiding := !hiding @ parenthesized cursor import_item
    else if Cursor.accept_keyword cursor "renaming" then
      renaming := !renaming @ parenthesized cursor rename
    else if Cursor.keyword cursor "public" then (
      let token = Cursor.take cursor in
      if !public_keyword = None then public_keyword := Some token)
    else running := false
  done;
  {
    Concrete.using = !using;
    Concrete.hiding = !hiding;
    Concrete.renaming = !renaming;
    Concrete.public_keyword = !public_keyword;
  }
