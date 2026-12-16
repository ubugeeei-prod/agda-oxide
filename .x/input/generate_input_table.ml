(* Extract Agda's input method translations from agda-input.el and print the
   OCaml table of agda-oxide/input. Only the [agda-input-translations] form is
   read: its entries are [("key" . ("a" "b"))] or
   [("key" . ,(agda-input-to-string-list "ab"))]. *)

type sexp = Atom of string | Text of string | List of sexp list | Dotted

exception Malformed of string

let malformed offset reason =
  raise (Malformed (Printf.sprintf "byte %d: %s" offset reason))

(* Read one S-expression at [offset]. Comments, quotes, backquotes and
   commas are skipped: the table only needs the structure. *)
let rec read source offset =
  let length = String.length source in
  let rec skip offset =
    if offset >= length then offset
    else
      match source.[offset] with
      | ' ' | '\t' | '\n' | '\r' | '\'' | '`' | ',' -> skip (offset + 1)
      | ';' -> (
          match String.index_from_opt source offset '\n' with
          | Some line -> skip (line + 1)
          | None -> length)
      | _ -> offset
  in
  let offset = skip offset in
  if offset >= length then malformed offset "unexpected end of input"
  else
    match source.[offset] with
    | '(' ->
        let rec items offset acc =
          let offset = skip offset in
          if offset >= length then malformed offset "unclosed list"
          else if source.[offset] = ')' then (List (List.rev acc), offset + 1)
          else
            let item, offset = read source offset in
            items offset (item :: acc)
        in
        items (offset + 1) []
    | ')' -> malformed offset "unexpected )"
    | '"' ->
        let text = Buffer.create 16 in
        let rec chars offset =
          if offset >= length then malformed offset "unclosed string"
          else
            match source.[offset] with
            | '"' -> (Text (Buffer.contents text), offset + 1)
            | '\\' when offset + 1 < length ->
                (match source.[offset + 1] with
                | 'n' -> Buffer.add_char text '\n'
                | 't' -> Buffer.add_char text '\t'
                | '\n' -> ()
                | other -> Buffer.add_char text other);
                chars (offset + 2)
            | other ->
                Buffer.add_char text other;
                chars (offset + 1)
        in
        chars (offset + 1)
    | _ ->
        let rec atom stop =
          if stop >= length then stop
          else
            match source.[stop] with
            | ' ' | '\t' | '\n' | '\r' | '(' | ')' | '"' | ';' -> stop
            | _ -> atom (stop + 1)
        in
        let stop = atom offset in
        let name = String.sub source offset (stop - offset) in
        ((if name = "." then Dotted else Atom name), stop)

(* The scalars of [text] except spaces and newlines, as Agda's
   [agda-input-to-string-list]. *)
let scalars text =
  let rec go offset acc =
    if offset >= String.length text then List.rev acc
    else
      let decoded = String.get_utf_8_uchar text offset in
      let width = Uchar.utf_decode_length decoded in
      let scalar = String.sub text offset width in
      go (offset + width)
        (if scalar = " " || scalar = "\n" then acc else scalar :: acc)
  in
  go 0 []

let entry = function
  | List [ Text key; Dotted; List candidates ] ->
      let candidate = function
        | Text text -> text
        | _ -> raise (Malformed ("candidate of " ^ key))
      in
      let candidates =
        match candidates with
        | [ Atom "agda-input-to-string-list"; Text text ] -> scalars text
        | candidates -> List.map candidate candidates
      in
      (key, candidates)
  | _ -> raise (Malformed "translation entry")

let translations source =
  let marker = "(defcustom agda-input-translations" in
  let rec find offset =
    if offset + String.length marker > String.length source then
      raise (Malformed "agda-input-translations not found")
    else if String.sub source offset (String.length marker) = marker then offset
    else find (offset + 1)
  in
  match read source (find 0) with
  | ( List
        (Atom "defcustom"
        :: Atom "agda-input-translations"
        :: List [ Atom "let"; _; List entries ]
        :: _),
      _ ) ->
      List.map entry entries
  | _ -> raise (Malformed "unexpected agda-input-translations form")

(* Later entries for a key append their candidates, as [quail-defrule] does
   with its append flag. A repeated candidate is kept once, and a key
   without candidates is dropped, as [agda-input-nonempty] drops it. *)
let merge entries =
  let order = ref [] in
  let table = Hashtbl.create 1024 in
  List.iter
    (fun (key, candidates) ->
      let known =
        match Hashtbl.find_opt table key with
        | Some known -> known
        | None ->
            order := key :: !order;
            []
      in
      let added =
        List.fold_left
          (fun known candidate ->
            if List.mem candidate known then known else known @ [ candidate ])
          known candidates
      in
      Hashtbl.replace table key added)
    entries;
  List.rev !order
  |> List.filter_map (fun key ->
         match Hashtbl.find table key with
         | [] -> None
         | candidates -> Some (key, candidates))

(* One record per key: the key, then each candidate, separated by U+001F and
   ended by U+001E. Neither occurs in the table. *)
let encode entries =
  let buffer = Buffer.create 65536 in
  List.iter
    (fun (key, candidates) ->
      List.iter
        (fun text ->
          if String.contains text '\x1e' || String.contains text '\x1f' then
            raise (Malformed ("separator in " ^ key)))
        (key :: candidates);
      Buffer.add_string buffer (String.concat "\x1f" (key :: candidates));
      Buffer.add_char buffer '\x1e')
    entries;
  Buffer.contents buffer

(* Print a string literal in lines of about 80 bytes, breaking only after a
   record so that no scalar or escape is split. *)
let print_literal name text =
  Printf.printf "let %s =\n  \"" name;
  let column = ref 0 in
  String.iter
    (fun char ->
      let escaped =
        match char with
        | '"' -> "\\\""
        | '\\' -> "\\\\"
        | '\x1e' -> "\\030"
        | '\x1f' -> "\\031"
        | char -> String.make 1 char
      in
      print_string escaped;
      column := !column + String.length escaped;
      if char = '\x1e' && !column >= 72 then (
        print_string "\\\n   ";
        column := 0))
    text;
  print_endline "\""

let () =
  match Sys.argv with
  | [| _; path |] -> (
      try
        let source = In_channel.with_open_bin path In_channel.input_all in
        let entries = merge (translations source) in
        print_endline
          "(* Generated from Agda 2.8.0 src/data/emacs-mode/agda-input.el. See \
           the README. *)\n";
        Printf.printf "let count = %d\n\n" (List.length entries);
        print_literal "records" (encode entries)
      with Malformed reason ->
        prerr_endline ("generate_input_table: " ^ reason);
        exit 2)
  | _ ->
      prerr_endline "usage: generate_input_table agda-input.el";
      exit 2
