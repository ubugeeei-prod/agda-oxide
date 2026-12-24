(* The lower 31 bits are the concrete token index. The sign bit marks a
   new line. Lex bounds token indices by the source's 31-bit byte length. *)
module Entries = struct
  type t = int32_u array

  external make : ('a : any separable). int -> 'a -> 'a array @@ portable
    = "%makearray_dynamic"
  [@@layout_poly]

  external get : ('a : any separable). 'a array -> int -> 'a @@ portable
    = "%array_safe_get"
  [@@layout_poly]

  external set : ('a : any separable). 'a array -> int -> 'a -> unit @@ portable
    = "%array_safe_set"
  [@@layout_poly]

  external box : int32_u -> int32 @@ portable = "%box_int32"
  external unbox : int32 -> int32_u @@ portable = "%unbox_int32"

  let create count : t = make count #0l

  let[@zero_alloc strict] write (entries : t) position token begins_line =
    let encoded = if begins_line then token - 0x8000_0000 else token in
    set entries position (unbox (Int32.of_int encoded))

  let[@zero_alloc strict] read (entries : t) position =
    Int32.to_int (box (get entries position))

  let[@zero_alloc strict] token entries position =
    read entries position land 0x7fff_ffff

  let[@zero_alloc strict] begins_line entries position =
    read entries position < 0
end

type cursor = {
  tokens : Lex.t;
  significant : Entries.t;
  count : int;
  mutable position : int;
  mutable indent : int;
  mutable tentative_parent : int;
  mutable item : int;
  mutable nodes : int;
  mutable depth : int;
  mutable has_imports_or_pragmas : bool;
  mutable first_erasure : int option;
  mutable first_cohesion : int option;
  mutable relevance_attributes : int list;
  mutable ignored_attributes : Concrete.ignored_attribute list;
  max_nodes : int;
  max_depth : int;
  mutable declaration : cursor -> Concrete.declaration;
}

let token_at cursor position =
  if position < cursor.count then Entries.token cursor.significant position
  else Lex.count cursor.tokens

let raw_kind cursor position = Lex.kind cursor.tokens (token_at cursor position)

let column_at cursor position =
  Lex.column cursor.tokens (token_at cursor position)

let begins_line cursor position =
  position < cursor.count && Entries.begins_line cursor.significant position

let visible cursor position =
  position < cursor.count
  && (position = cursor.item
     || not
          (begins_line cursor position
          && column_at cursor position <= cursor.indent))

let kind cursor =
  if visible cursor cursor.position then raw_kind cursor cursor.position
  else Lex.End

let fail_at token message = raise (Concrete.Error { token; message })
let fail cursor message = fail_at (token_at cursor cursor.position) message
let unsupported cursor feature = fail cursor ("unsupported syntax: " ^ feature)

let take cursor =
  let token = token_at cursor cursor.position in
  if cursor.tentative_parent >= 0 && begins_line cursor cursor.position then
    cursor.tentative_parent <- -1;
  cursor.position <- cursor.position + 1;
  token

let name cursor =
  match kind cursor with
  | Lex.Name -> take cursor
  | _ -> fail cursor "expected a name"

let matches cursor position text =
  position < cursor.count
  && Lex.matches cursor.tokens (Entries.token cursor.significant position) text

let word cursor text =
  visible cursor cursor.position && matches cursor cursor.position text

let keyword cursor text = kind cursor = Lex.Keyword && word cursor text

let adjacent cursor position =
  position + 1 < cursor.count
  && Entries.token cursor.significant (position + 1)
     = Entries.token cursor.significant position + 1

(* A dot at the cursor written with no space on either side, as in [M.x] or
   [0.5]. *)
let[@inline] joining_dot cursor =
  raw_kind cursor cursor.position = Lex.Dot
  && adjacent cursor (cursor.position - 1)
  && adjacent cursor cursor.position

let fraction_follows cursor =
  joining_dot cursor
  &&
  match raw_kind cursor (cursor.position + 1) with
  | Lex.Decimal -> true
  | Lex.Exponent ->
      (Lex.text cursor.tokens
         (Entries.token cursor.significant (cursor.position + 1))).[0]
      <> '-'
  | _ -> false

let fixity_level cursor token =
  match kind cursor with
  | Lex.Decimal | Lex.Negative | Lex.Name | Lex.Exponent -> (
      let text = Lex.text cursor.tokens (take cursor) in
      let text =
        if fraction_follows cursor then (
          ignore (take cursor);
          text ^ "." ^ Lex.text cursor.tokens (take cursor))
        else text
      in
      match float_of_string_opt text with
      | Some level when Float.is_finite level -> level
      | _ -> fail_at token "invalid fixity level")
  | _ -> fail cursor "expected a fixity level"

let accept cursor expected =
  if kind cursor = expected then (
    ignore (take cursor);
    true)
  else false

(* Take the keyword [text] when it comes next. *)
let accept_keyword cursor text =
  if keyword cursor text then (
    ignore (take cursor);
    true)
  else false

let expect cursor expected =
  if not (accept cursor expected) then
    fail cursor ("expected " ^ Lex.kind_name expected)

let expect_word cursor text =
  if word cursor text then ignore (take cursor)
  else fail cursor ("expected " ^ text)

let spend cursor =
  if cursor.nodes >= cursor.max_nodes then raise Concrete.Resource_exhausted;
  cursor.nodes <- cursor.nodes + 1

let node cursor first form =
  spend cursor;
  { Concrete.first; last = token_at cursor (cursor.position - 1); form }

let enter cursor =
  if cursor.depth >= cursor.max_depth then raise Concrete.Resource_exhausted;
  cursor.depth <- cursor.depth + 1

let leave cursor = cursor.depth <- cursor.depth - 1

(* A block starting on the keyword's line is tentative. A nested block can
   start left of that column if it still lies inside the confirmed layout. *)
let block ?(column = 0) cursor parse_item =
  let indent = cursor.indent in
  let tentative_parent = cursor.tentative_parent in
  let confirmed = if tentative_parent < 0 then indent else tentative_parent in
  let item = cursor.item in
  let items = ref [] in
  let position = cursor.position in
  let closes () =
    match raw_kind cursor cursor.position with
    | Lex.End | Lex.Right_paren | Lex.Right_brace | Lex.Right_instance -> true
    (* No item starts with [where]: at an item's column it belongs to the
       enclosing clause, as after a [do] block. *)
    | Lex.Keyword ->
        matches cursor cursor.position "in"
        || matches cursor cursor.position "where"
    | _ -> false
  in
  (if position < cursor.count && not (closes ()) then
     let continued = column > 0 in
     let column = if continued then column else column_at cursor position in
     if column > confirmed then (
       cursor.indent <- column;
       cursor.tentative_parent <-
         (if continued || begins_line cursor position then -1 else confirmed);
       let running = ref true in
       while !running do
         cursor.item <- cursor.position;
         items := parse_item cursor :: !items;
         if
           cursor.position < cursor.count
           && raw_kind cursor cursor.position = Lex.Semicolon
           && visible cursor cursor.position
         then (
           ignore (take cursor);
           if
             closes ()
             || begins_line cursor cursor.position
                && column_at cursor cursor.position < column
           then running := false)
         else if
           cursor.position < cursor.count
           && begins_line cursor cursor.position
           && column_at cursor cursor.position = column
           && not (closes ())
         then ()
         else running := false
       done;
       (* A confirmed inner block also confirms shallower enclosing blocks. *)
       cursor.tentative_parent <-
         (if cursor.tentative_parent < 0 && column > indent then -1
          else tentative_parent)));
  cursor.indent <- indent;
  cursor.item <- item;
  List.rev !items

let cursor_of ?(max_depth = 1024) ?(max_nodes = 16_000_000) tokens =
  if max_depth < 0 || max_nodes < 0 then
    invalid_arg "Parse.parse: negative limit";
  let count = Lex.significant_count tokens in
  let significant = Entries.create count in
  Lex.iter_significant tokens (fun ~position ~index ~begins_line ->
      Entries.write significant position index begins_line);
  {
    tokens;
    significant;
    count;
    position = 0;
    indent = 0;
    tentative_parent = -1;
    item = -1;
    nodes = 0;
    depth = 0;
    has_imports_or_pragmas = false;
    first_erasure = None;
    first_cohesion = None;
    relevance_attributes = [];
    ignored_attributes = [];
    max_nodes;
    max_depth;
    declaration = (fun _ -> raise Concrete.Resource_exhausted);
  }
