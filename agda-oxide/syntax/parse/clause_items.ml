(* What a clause carries between its patterns and its body: rewrites, [using]
   bindings, and [with] expressions. *)

(* Split [p ← e] into [e] and [Some (p, arrow)]. Anything else is itself. *)
let split_inversion (cursor : Cursor.cursor) (written : Concrete.expr) ~missing
    =
  let is_arrow (expr : Concrete.expr) =
    expr.first = expr.last
    && (Lex.matches cursor.tokens expr.first "←"
       || Lex.matches cursor.tokens expr.first "<-")
  in
  let application (arrow : Concrete.expr) ~last (atoms : Concrete.expr list) :
      Concrete.expr =
    match atoms with
    | [] -> Cursor.fail_at arrow.first missing
    | [ expression ] -> expression
    | { first; _ } :: _ ->
        Cursor.spend cursor;
        { first; last; form = Raw_app atoms }
  in
  let rec split (reversed : Concrete.expr list) (atoms : Concrete.expr list) =
    match atoms with
    | arrow :: after when is_arrow arrow ->
        let last =
          match reversed with [] -> arrow.first | atom :: _ -> atom.last
        in
        let pattern = application arrow ~last (List.rev reversed) in
        (application arrow ~last:written.last after, Some (pattern, arrow.first))
    | atom :: rest -> split (atom :: reversed) rest
    | [] -> (written, None)
  in
  match written.form with
  | _ when is_arrow written -> Cursor.fail_at written.first missing
  | Raw_app atoms -> split [] atoms
  | _ -> (written, None)

(* The first item requires its keyword. Later items can repeat it or use
   a bar, as in [rewrite p | q rewrite r]. *)
let[@tail_mod_cons] rec nonempty_items cursor keyword read =
  let item = read cursor in
  if Cursor.accept cursor Lex.Bar || Cursor.accept_keyword cursor keyword then
    item :: nonempty_items cursor keyword read
  else [ item ]

let items cursor keyword read =
  if Cursor.accept_keyword cursor keyword then
    nonempty_items cursor keyword read
  else []

let rewrites cursor = items cursor "rewrite" Grammar.expression

let using_binding cursor =
  let written = Grammar.expression cursor in
  let value, inversion =
    split_inversion cursor written
      ~missing:"a using binding needs a pattern and an expression"
  in
  match inversion with
  | Some (pattern, _) -> (pattern, value)
  | None -> Cursor.fail_at written.first "a using binding needs a left arrow"

(* [using p ← e | q ← f]: patterns matched against values before the
   right-hand side. *)
let using_bindings cursor = items cursor "using" using_binding

(* Agda's WithExprs uses Application3. A lambda or let can occur inside
   an atom, but cannot be the unparenthesized tail of the application. *)
let with_application cursor =
  Cursor.enter cursor;
  let require_atom () =
    if Grammar.starts_tail cursor || Cursor.kind cursor = Lex.Arrow then
      Cursor.fail cursor "parenthesize this expression in a with clause"
  in
  require_atom ();
  let first = Grammar.atom cursor in
  let result =
    if not (Grammar.starts_atom cursor) then first
    else
      let atoms = ref [ first ] in
      while Grammar.starts_atom cursor do
        atoms := Grammar.atom cursor :: !atoms
      done;
      Cursor.node cursor first.first (Raw_app (List.rev !atoms))
  in
  require_atom ();
  Cursor.leave cursor;
  result

(* [e], [p ← e], or either with [in eq]. *)
let with_item cursor ~starts_group : Concrete.with_expr =
  let written = with_application cursor in
  let expression, inversion =
    split_inversion cursor written
      ~missing:"an inline with needs a pattern and an expression"
  in
  let binder =
    if Cursor.accept_keyword cursor "in" then Some (Cursor.name cursor)
    else None
  in
  { expression; binder; inversion; starts_group; rewrites_after = [] }

(* [with e | p ← f in eq] groups. Inline items, written with an inversion
   pattern, come before ordinary ones and may end with [rewrite]. Each further
   [with] after only inline items enters one more nesting level; the caller
   restores the depth after the clause. *)
let withs cursor =
  let reversed = ref [] and ordinary = ref false in
  let read_item ~starts_group =
    let item = with_item cursor ~starts_group in
    (match item.inversion with
    | None -> ordinary := true
    | Some (_, arrow) when !ordinary ->
        Cursor.fail_at arrow "an inline with item cannot follow an ordinary one"
    | Some _ -> ());
    reversed := item :: !reversed
  in
  while Cursor.keyword cursor "with" do
    let is_first = !reversed = [] in
    if not (is_first || !ordinary) then Cursor.enter cursor;
    ignore (Cursor.take cursor);
    read_item ~starts_group:(not is_first);
    while Cursor.accept cursor Lex.Bar do
      read_item ~starts_group:false
    done;
    if (not !ordinary) && Cursor.keyword cursor "rewrite" then
      match !reversed with
      | final :: preceding ->
          reversed :=
            { final with rewrites_after = rewrites cursor } :: preceding
      | [] -> Cursor.fail cursor "expected an inline with item before rewrite"
  done;
  List.rev !reversed
