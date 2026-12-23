(* The lexer's part of a dump: the token tree, which spells every source
   byte, and the lexical diagnostics. *)

module Rows = Dump_rows

let append, range, row, start_row = Rows.(append, range, row, start_row)

let tree_kind = function
  | Tree.Root -> "root"
  | Tree.Group -> "group"
  | Tree.Text -> "text"
  | Tree.Space -> "space"
  | Tree.Comment -> "comment"
  | Tree.Delimiter -> "delimiter"
  | Tree.Error -> "error"

(* Refuse a tree that cannot fit before building it. Every input byte is
   printed at least once, and every leaf row adds at least sixteen bytes of
   labels, range, quoting, and indentation. *)
let reserve_tree (rows : Rows.t) ~bytes ~tokens =
  Rows.reserve rows bytes;
  if tokens > (Rows.room rows - bytes) / 16 then
    raise (Rows.Resource_exhausted Output_bytes);
  let depth = if tokens = 0 then 1 else 2 in
  if rows.output.max_depth < depth then raise (Rows.Resource_exhausted Nesting)

let tree (rows : Rows.t) =
  let { Rows.tokens; _ } = rows.output in
  let bytes = Source.bytes (Lex.source tokens) in
  let count = Lex.count tokens in
  reserve_tree rows ~bytes:(String.length bytes) ~tokens:count;
  let root = Tree.root (Lex.tree (Tree.create_store ~capacity:0) tokens) in
  (* [index] is the token of the first leaf. The result is the token after
     the last one. *)
  let rec node rows index view =
    let kind = Tree.kind view in
    let first = Tree.offset view and stop = Tree.end_offset view in
    start_row rows (tree_kind kind);
    match kind with
    | Tree.Root | Tree.Group ->
        range rows first stop;
        append rows "\n";
        let children = Rows.nested rows in
        let mutable next = index in
        for child = 0 to Tree.child_count view - 1 do
          match Tree.child view child with
          | Some view -> next <- node children next view
          | None -> assert false
        done;
        next
    | _ ->
        append rows "/";
        append rows (Lex.kind_name (Lex.kind tokens index));
        range rows first stop;
        append rows " ";
        Rows.quoted rows bytes first stop;
        append rows "\n";
        index + 1
  in
  row rows "tree";
  let seen = node (Rows.nested rows) 0 root in
  if seen <> count then failwith "Lossless_dump: tree and token count differ"

let error_name = function
  | Lex.Invalid_utf8 -> "invalid_utf8"
  | Lex.Invalid_literate -> "invalid_literate"
  | Lex.Control_character -> "control_character"
  | Lex.Invalid_name -> "invalid_name"
  | Lex.Unterminated_comment -> "unterminated_comment"
  | Lex.Unterminated_literal -> "unterminated_literal"
  | Lex.Unterminated_hole -> "unterminated_hole"
  | Lex.Unterminated_markup -> "unterminated_markup"
  | Lex.Unterminated_splice -> "unterminated_splice"
  | Lex.Invalid_markup -> "invalid_markup"

let diagnostics (rows : Rows.t) =
  let { Rows.tokens; _ } = rows.output in
  List.iter
    (fun ({ error; start; length; _ } : Lex.diagnostic) ->
      start_row rows "lexical ";
      append rows (error_name error);
      range rows start (start + length);
      append rows "\n")
    (Lex.diagnostics tokens);
  let omitted = Lex.omitted_diagnostics tokens in
  if omitted > 0 then row rows (Printf.sprintf "lexical omitted %d" omitted)
