type edit = { token : int; start : int; removed : int; inserted : string }

exception Invalid_source
exception Resource_exhausted

let is_blank c = c = ' ' || c = '\t'

(* The length of a range once its trailing ASCII spaces and tabs are removed. *)
let without_trailing_blanks source ~start ~length =
  let kept = ref length in
  while !kept > 0 && is_blank source.[start + !kept - 1] do
    decr kept
  done;
  !kept

(* Markup under [--html-syntax] is indented by its structure. A line inside
   [html⟦ … ⟧] starts [2 * (depth + 1)] columns right of the line holding
   [html⟦], where [depth] counts the elements open around it. A closing tag
   counts the element it closes, attributes that continue a tag one level
   more, and the line of [⟧] none. Only blanks after a line end change. JSX
   drops the blanks around each line break inside text, so the text that a
   block means stays the same. Lines inside splices and comments keep their
   bytes, since a splice is Agda with its own layout. *)
type indentation = { at : int; token : int; blanks : int; column : int }

let is_line_end c = c = '\n' || c = '\r'

(* The end of the run of blanks that starts at [offset]. *)
let rec blanks_end source offset =
  if offset < String.length source && is_blank source.[offset] then
    blanks_end source (offset + 1)
  else offset

(* The indentation of the line that holds the byte [offset]. *)
let line_indent source offset =
  let rec line_start index =
    if index > 0 && not (is_line_end source.[index - 1]) then
      line_start (index - 1)
    else index
  in
  let start = line_start offset in
  blanks_end source start - start

(* The token after the brace that closes a splice, [braces] deep in it. *)
let rec splice_end tokens index braces =
  if index >= Lex.count tokens then index
  else
    match Lex.kind tokens index with
    | Lex.Left_brace -> splice_end tokens (index + 1) (braces + 1)
    | Lex.Right_brace when braces = 0 -> index + 1
    | Lex.Right_brace -> splice_end tokens (index + 1) (braces - 1)
    | _ -> splice_end tokens (index + 1) braces

let markup_indentation tokens source =
  let count = Lex.count tokens in
  let indents = ref [] in
  let block opening =
    let base = line_indent source (Lex.token tokens opening).#start in
    let depth = ref 0 and in_tag = ref false and closing_tag = ref false in
    let column extra = base + (2 * (!depth + 1)) + extra in
    (* The indentation a line takes when it starts with [token]. *)
    let wanted token =
      match Lex.kind tokens token with
      | Lex.Markup_close -> Some base
      | Lex.End_tag_open -> Some (column (-2))
      | (Lex.Tag_close | Lex.Self_close) when !in_tag -> Some (column 0)
      | _ when !in_tag -> Some (column 2)
      | Lex.Newline | Lex.End -> None
      | _ -> Some (column 0)
    in
    (* Indent the line from [start], whose blanks are part of [token] and end
       at [first]. *)
    let indent_line ~start ~first ~token column =
      Option.iter
        (fun column ->
          indents :=
            { at = start; token; blanks = first - start; column } :: !indents)
        column
    in
    let after_newline index =
      let token = Lex.token tokens index in
      let start = token.#start + token.#length in
      let first = blanks_end source start in
      let next =
        if Lex.kind tokens (index + 1) = Lex.Whitespace then index + 2
        else index + 1
      in
      if first < String.length source && not (is_line_end source.[first]) then
        indent_line ~start ~first ~token:(index + 1) (wanted next)
    in
    let text_lines index =
      let token = Lex.token tokens index in
      let stop = token.#start + token.#length in
      let rec lines offset =
        match String.index_from_opt source offset '\n' with
        | Some newline when newline < stop ->
            let start = newline + 1 in
            let first = min (blanks_end source start) stop in
            if first = stop then
              indent_line ~start ~first ~token:index (wanted (index + 1))
            else if not (is_line_end source.[first]) then
              indent_line ~start ~first ~token:index (Some (column 0));
            lines start
        | _ -> ()
      in
      lines token.#start
    in
    let open_tag ~closing =
      in_tag := true;
      closing_tag := closing
    in
    let rec walk index =
      if index >= count then index
      else
        match Lex.kind tokens index with
        | Lex.Markup_close -> index + 1
        | Lex.Left_brace -> walk (splice_end tokens (index + 1) 0)
        | kind ->
            (match kind with
            | Lex.Tag_open -> open_tag ~closing:false
            | Lex.End_tag_open -> open_tag ~closing:true
            | Lex.Tag_close ->
                in_tag := false;
                if !closing_tag then depth := max 0 (!depth - 1) else incr depth
            | Lex.Self_close -> in_tag := false
            | Lex.Newline -> after_newline index
            | Lex.Markup_text -> text_lines index
            | _ -> ());
            walk (index + 1)
    in
    walk (opening + 1)
  in
  let rec scan index =
    if index < count then
      match Lex.kind tokens index with
      | Lex.Markup_open -> scan (block index)
      | _ -> scan (index + 1)
  in
  if Lex.markup tokens then scan 0;
  List.rev !indents

(* Remove the blanks before each line break inside markup text: JSX drops
   them. The latest edit comes first. *)
let markup_trailing_blanks tokens source =
  let edits = ref [] in
  let text_lines index =
    let token = Lex.token tokens index in
    let start = token.#start in
    let stop = start + token.#length in
    let rec lines offset =
      match String.index_from_opt source offset '\n' with
      | Some newline when newline < stop ->
          let line_end =
            if newline > start && source.[newline - 1] = '\r' then newline - 1
            else newline
          in
          let first =
            start
            + without_trailing_blanks source ~start ~length:(line_end - start)
          in
          if first < line_end then
            edits :=
              {
                token = index;
                start = first;
                removed = line_end - first;
                inserted = "";
              }
              :: !edits;
          lines (newline + 1)
      | _ -> ()
    in
    lines start
  in
  for index = 0 to Lex.count tokens - 1 do
    if Lex.kind tokens index = Lex.Markup_text then text_lines index
  done;
  !edits

(* Write the blanks of a markup line as spaces up to its column, unless they
   are that already. *)
let indentation_edit source { at; token; blanks; column } =
  let spelled =
    blanks = column
    && String.for_all (fun c -> c = ' ') (String.sub source at blanks)
  in
  if spelled then None
  else
    Some
      { token; start = at; removed = blanks; inserted = String.make column ' ' }

let by_start (left : edit) (right : edit) = Int.compare left.start right.start

(* The edits inside [html⟦ … ⟧] blocks in source order, one per place. *)
let markup_edits tokens source =
  if not (Lex.markup tokens) then []
  else
    let indentation =
      List.filter_map (indentation_edit source)
        (markup_indentation tokens source)
    in
    List.sort_uniq by_start
      (List.rev_append indentation (markup_trailing_blanks tokens source))

let plan ?(max_edits = 100_000) tokens =
  if max_edits < 0 then invalid_arg "Fmt.plan: negative edit limit";
  if Lex.has_errors tokens then raise Invalid_source;
  let source = Source.bytes (Lex.source tokens) in
  let edits = ref [] in
  let count = ref 0 in
  let charge () =
    if !count = max_edits then raise Resource_exhausted;
    incr count
  in
  let add token start removed inserted =
    charge ();
    edits := { token; start; removed; inserted } :: !edits
  in
  let retained = ref 0 in
  let last = ref Lex.End in
  for index = 0 to Lex.count tokens - 1 do
    let token = Lex.token tokens index in
    let next = (Lex.token tokens (index + 1)).#kind in
    let kept =
      if token.#kind = Lex.Whitespace && (next = Lex.Newline || next = Lex.End)
      then
        without_trailing_blanks source ~start:token.#start ~length:token.#length
      else token.#length
    in
    if kept < token.#length then
      add index (token.#start + kept) (token.#length - kept) "";
    retained := !retained + kept;
    if kept > 0 then last := token.#kind
  done;
  if !retained > 0 && !last <> Lex.Newline then
    add (Lex.count tokens) (String.length source) 0 "\n";
  let markup = markup_edits tokens source in
  List.iter (fun _ -> charge ()) markup;
  List.merge by_start (List.rev !edits) markup

(* Copy [source] once, replacing each planned range. Without markup the plan
   adds at most the final newline, so the output is at most one byte longer;
   markup indentation can add blanks. *)
let apply source edits =
  let added =
    List.fold_left
      (fun added edit -> added + String.length edit.inserted)
      0 edits
  in
  if String.length source + added >= Sys.max_string_length then
    raise Resource_exhausted;
  let build =
    Build.create ~initial_capacity:(String.length source)
      ~limit:(String.length source + added)
  in
  let cursor = ref 0 in
  List.iter
    (fun edit ->
      Build.append_slice build source ~start:!cursor
        ~length:(edit.start - !cursor);
      Build.append build edit.inserted;
      cursor := edit.start + edit.removed)
    edits;
  Build.append_slice build source ~start:!cursor
    ~length:(String.length source - !cursor);
  Build.contents build

let render ?max_edits tokens =
  let edits = plan ?max_edits tokens in
  let source = Source.bytes (Lex.source tokens) in
  match edits with [] -> source | _ -> apply source edits
