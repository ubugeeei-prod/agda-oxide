type occurrence = { start : int; length : int; symbol : symbol }

and symbol = {
  name : string;
  qualified : string;
  kind : kind;
  type_ : string option;
  module_name : string option;
  builtins : string list;
  site : site option;
  relation : relation;
}

and relation =
  | Unrelated
  | Constructors of member list
  | Fields of member list
  | Constructor_of of string
  | Field_of of string

and member = { member_name : string; member_type : string option }

and kind =
  | Function
  | Postulate
  | Primitive
  | Datatype
  | Record
  | Constructor
  | Field
  | Macro
  | Pattern_synonym
  | Generalizable
  | Variable
  | Module
  | Sort
  | Literal

and site = {
  site_module : string;
  path : string;
  source : Source.t;
  site_start : int;
  site_length : int;
}

type highlight = {
  offset : int;  (** Start byte of the occurrence. *)
  width : int;  (** Its length in bytes. *)
  role : kind;
  library : bool;
  declaration : bool;
}

(* Occurrences sorted by start, outer spans first. The spans nest, and
   [parents.(i)] is the innermost kept span containing span [i], or -1. *)
type t = {
  occurrences : occurrence iarray;
  parents : int iarray;
  truncated : bool;
}

let contains occurrence offset =
  occurrence.start <= offset && offset < occurrence.start + occurrence.length

(* The last occurrence starting at or before [offset] is the innermost
   candidate. When it ends before [offset], every span containing [offset]
   that starts no later contains it as well, so the answer is among its
   enclosing spans, innermost first. *)
let find index ~offset =
  let occurrences = index.occurrences in
  let rec last low high =
    if low >= high then low - 1
    else
      let middle = low + ((high - low) / 2) in
      if (Iarray.get occurrences middle).start <= offset then
        last (middle + 1) high
      else last low middle
  in
  let rec enclosing candidate =
    if candidate < 0 then None
    else
      let occurrence = Iarray.get occurrences candidate in
      if contains occurrence offset then Some occurrence
      else enclosing (Iarray.get index.parents candidate)
  in
  enclosing (last 0 (Iarray.length occurrences))

let at_cursor index ~offset =
  match find index ~offset with
  | Some _ as found -> found
  | None when offset > 0 -> find index ~offset:(offset - 1)
  | None -> None

let empty =
  {
    occurrences = Iarray.of_list [];
    parents = Iarray.of_list [];
    truncated = false;
  }

let build ~source_length ~truncated recorded =
  let within occurrence =
    occurrence.length > 0 && occurrence.start >= 0
    && occurrence.start <= source_length - occurrence.length
  in
  let numbered =
    List.mapi (fun order occurrence -> (order, occurrence)) recorded
  in
  let numbered =
    List.filter (fun (_, occurrence) -> within occurrence) numbered
  in
  (* Outer spans first; the latest recording of an exact span comes first. *)
  let ordered =
    List.stable_sort
      (fun (left_order, left) (right_order, right) ->
        match Int.compare left.start right.start with
        | 0 -> (
            match Int.compare right.length left.length with
            | 0 -> Int.compare right_order left_order
            | order -> order)
        | order -> order)
      numbered
  in
  let kept = ref [] and parents = ref [] and count = ref 0 in
  (* [open_spans] holds the kept spans that may still contain later ones,
     innermost first, with their positions. *)
  let rec close open_spans start =
    match open_spans with
    | (_, occurrence) :: outer
      when occurrence.start + occurrence.length <= start ->
        close outer start
    | _ -> open_spans
  in
  let rec add open_spans previous = function
    | [] -> ()
    | (_, occurrence) :: rest -> (
        let same =
          match previous with
          | Some kept ->
              kept.start = occurrence.start && kept.length = occurrence.length
          | None -> false
        in
        if same then add open_spans previous rest
        else
          let open_spans = close open_spans occurrence.start in
          match open_spans with
          | (_, outer) :: _
            when occurrence.start + occurrence.length
                 > outer.start + outer.length ->
              add open_spans previous rest
          | _ ->
              let parent =
                match open_spans with (index, _) :: _ -> index | [] -> -1
              in
              kept := occurrence :: !kept;
              parents := parent :: !parents;
              let index = !count in
              incr count;
              add ((index, occurrence) :: open_spans) (Some occurrence) rest)
  in
  add [] None ordered;
  {
    occurrences = Iarray.of_list (List.rev !kept);
    parents = Iarray.of_list (List.rev !parents);
    truncated;
  }

let occurrences index = Iarray.to_list index.occurrences
let truncated index = index.truncated

let same_site first second =
  first.site_start = second.site_start
  && first.site_length = second.site_length
  && String.equal first.path second.path
  && String.equal first.site_module second.site_module

let selected index source ~offset =
  match at_cursor index ~offset with
  | Some _ as found -> found
  | None ->
      let bytes = Source.bytes source in
      let binder { symbol; _ } =
        match symbol with
        | { kind = Variable; site = Some site; _ }
          when site.site_start <= offset
               && offset - site.site_start <= site.site_length
               && String.equal bytes (Source.bytes site.source) ->
            Some { start = site.site_start; length = site.site_length; symbol }
        | _ -> None
      in
      List.find_map binder (occurrences index)

let kind_name = function
  | Function -> "function"
  | Postulate -> "postulate"
  | Primitive -> "primitive"
  | Datatype -> "datatype"
  | Record -> "record type"
  | Constructor -> "constructor"
  | Field -> "field"
  | Macro -> "macro"
  | Pattern_synonym -> "pattern synonym"
  | Generalizable -> "generalizable variable"
  | Variable -> "local variable"
  | Module -> "module"
  | Sort -> "sort"
  | Literal -> "literal"

(* Comments before a declaration. Scan back from the start of its line:
   consecutive line comments, or a block comment closing on the line before,
   with nesting as Agda's lexer counts it. *)
let documentation_limit = 4096
let is_space character = character = ' ' || character = '\t' || character = '\r'

let trim_spaces text =
  let length = String.length text in
  let rec first index =
    if index < length && is_space text.[index] then first (index + 1) else index
  in
  let rec last index =
    if index > 0 && is_space text.[index - 1] then last (index - 1) else index
  in
  let start = first 0 in
  let stop = last length in
  if start >= stop then "" else String.sub text start (stop - start)

let line_start bytes offset =
  let rec back index =
    if index > 0 && bytes.[index - 1] <> '\n' then back (index - 1) else index
  in
  back offset

(* The line ending right before [offset], which starts a line. *)
let previous_line bytes offset =
  if offset = 0 then None
  else
    let stop = offset - 1 in
    let start = line_start bytes stop in
    Some (start, String.sub bytes start (stop - start))

let prefixed text prefix =
  String.length text >= String.length prefix
  && String.sub text 0 (String.length prefix) = prefix

let without_prefix text prefix =
  String.sub text (String.length prefix)
    (String.length text - String.length prefix)

(* A line comment's text without [--] and a leading [|] or space. *)
let line_comment line =
  let line = trim_spaces line in
  if prefixed line "--" then
    let rest = without_prefix line "--" in
    (* [-->] and similar names are no comments. *)
    let rec skip_dashes index =
      if index < String.length rest && rest.[index] = '-' then
        skip_dashes (index + 1)
      else index
    in
    let index = skip_dashes 0 in
    let rest = String.sub rest index (String.length rest - index) in
    match rest with
    | "" -> Some ""
    | _ when rest.[0] = ' ' || rest.[0] = '\t' || rest.[0] = '|' ->
        let rest = trim_spaces rest in
        Some
          (trim_spaces
             (if prefixed rest "|" then without_prefix rest "|" else rest))
    | _ -> None
  else None

let block_comment bytes stop =
  (* [stop] is just after the closing [-}]. Find its opening, counting the
     nested comments in between. *)
  let rec scan index depth =
    if index < 1 || stop - index > documentation_limit then None
    else if bytes.[index - 1] = '{' && bytes.[index] = '-' then
      if depth = 1 then Some (index - 1) else scan (index - 1) (depth - 1)
    else if bytes.[index - 1] = '-' && bytes.[index] = '}' then
      scan (index - 1) (depth + 1)
    else scan (index - 1) depth
  in
  match scan (stop - 3) 1 with
  | Some open_ when not (open_ + 2 < stop && bytes.[open_ + 2] = '#') ->
      let inner = String.sub bytes (open_ + 2) (stop - 2 - open_ - 2) in
      let inner = String.trim inner in
      let inner =
        if prefixed inner "|" then String.trim (without_prefix inner "|")
        else inner
      in
      Some inner
  | Some _ | None -> None

let documentation site =
  let bytes = Source.bytes site.source in
  if site.site_start < 0 || site.site_start > String.length bytes then None
  else
    let start = line_start bytes site.site_start in
    let rec lines offset collected used =
      match previous_line bytes offset with
      | Some (line_offset, line)
        when used + String.length line <= documentation_limit -> (
          match line_comment line with
          | Some text ->
              lines line_offset (text :: collected) (used + String.length line)
          | None -> (collected, offset))
      | Some _ | None -> (collected, offset)
    in
    match lines start [] 0 with
    | (_ :: _ as collected), _ ->
        let text = String.trim (String.concat "\n" collected) in
        if text = "" then None else Some text
    | [], _ -> (
        match previous_line bytes start with
        | Some (line_offset, line) ->
            let trimmed = trim_spaces line in
            let length = String.length trimmed in
            if length >= 2 && String.sub trimmed (length - 2) 2 = "-}" then
              (* The end of the trimmed line within the source. *)
              let rec stop index =
                if index > line_offset && is_space bytes.[index - 1] then
                  stop (index - 1)
                else index
              in
              match
                block_comment bytes (stop (line_offset + String.length line))
              with
              | Some "" | None -> None
              | Some text -> Some text
            else None
        | None -> None)

let builtin_scheme = "agx-builtin"
let builtin_prefix = "<builtin>/"
let builtin_uri_prefix = builtin_scheme ^ ":/"
let suffix = ".agda"

let builtin_module ~path =
  if prefixed path builtin_prefix then Some (without_prefix path builtin_prefix)
  else None

let builtin_uri name = builtin_uri_prefix ^ name ^ suffix

let builtin_uri_module uri =
  if
    prefixed uri builtin_uri_prefix
    && String.length uri
       > String.length builtin_uri_prefix + String.length suffix
    && Filename.check_suffix uri suffix
  then
    let name = without_prefix uri builtin_uri_prefix in
    let name = Filename.chop_suffix name suffix in
    if String.contains name '/' then None else Some name
  else None

(* The width in characters of UTF-8 text. *)
let width text =
  String.fold_left
    (fun count byte ->
      if Char.code byte land 0xc0 = 0x80 then count else count + 1)
    0 text

(* A type split at its top-level arrows. *)
let arrows type_ =
  let length = String.length type_ in
  let rec split depth start index acc =
    if index >= length then
      List.rev (String.sub type_ start (length - start) :: acc)
    else
      match type_.[index] with
      | '(' | '{' | '[' -> split (depth + 1) start (index + 1) acc
      | ')' | '}' | ']' -> split (depth - 1) start (index + 1) acc
      | ' '
        when depth = 0
             && index + 5 <= length
             && String.sub type_ index 5 = " \xe2\x86\x92 " ->
          split depth (index + 5) (index + 5)
            (String.sub type_ start (index - start) :: acc)
      | _ -> split depth start (index + 1) acc
  in
  split 0 0 0 []

let max_signature_width = 72

(* A segment that is one named binder, [{x : A}] or [(x : A)]: its
   brackets, names and type. *)
let binder segment =
  let length = String.length segment in
  let closes_at_end opening closing =
    length >= 2
    && segment.[0] = opening
    && segment.[length - 1] = closing
    &&
    let rec depth index level =
      if index >= length - 1 then true
      else
        match segment.[index] with
        | '(' | '{' | '[' -> depth (index + 1) (level + 1)
        | ')' | '}' | ']' -> level > 1 && depth (index + 1) (level - 1)
        | _ -> depth (index + 1) level
    in
    depth 0 0
  in
  let split opening closing =
    let inner = String.sub segment 1 (length - 2) in
    let rec colon index =
      if index + 3 > String.length inner then None
      else if String.sub inner index 3 = " : " then Some index
      else colon (index + 1)
    in
    Option.map
      (fun index ->
        ( opening,
          closing,
          String.sub inner 0 index,
          String.sub inner (index + 3) (String.length inner - index - 3) ))
      (colon 0)
  in
  if closes_at_end '{' '}' then split "{" "}"
  else if closes_at_end '(' ')' then split "(" ")"
  else None

(* Agda's telescope notation: consecutive named binders without arrows
   between them, and adjacent ones of the same type and brackets together,
   as in [{A : Set} {m n : Nat} → Vec A m]. *)
let telescope segments =
  let rec merge acc = function
    | [] -> List.rev acc
    | segment :: rest -> (
        match (binder segment, acc) with
        | Some (opening, closing, names, type_), `Binders groups :: earlier ->
            let groups =
              match groups with
              | (o, c, previous, t) :: older
                when o = opening && c = closing && String.equal t type_ ->
                  (o, c, previous ^ " " ^ names, t) :: older
              | _ -> (opening, closing, names, type_) :: groups
            in
            merge (`Binders groups :: earlier) rest
        | Some group, _ -> merge (`Binders [ group ] :: acc) rest
        | None, _ -> merge (`Plain segment :: acc) rest)
  in
  List.map
    (function
      | `Plain segment -> segment
      | `Binders groups ->
          String.concat " "
            (List.rev_map
               (fun (opening, closing, names, type_) ->
                 opening ^ names ^ " : " ^ type_ ^ closing)
               groups))
    (merge [] segments)

(* [name : type] on one line, or, when it is longer than the width, the
   type below the name with one argument per line, as Agda's standard
   library writes long signatures. *)
let signature name type_ =
  let segments = telescope (arrows type_) in
  let line = name ^ " : " ^ String.concat " \xe2\x86\x92 " segments in
  if width line <= max_signature_width then line
  else
    match segments with
    | first :: rest ->
        String.concat "\n"
          (name :: ("  : " ^ first)
          :: List.map (fun part -> "  \xe2\x86\x92 " ^ part) rest)
    | [] -> line

let caption_kind = function
  | Function -> "function"
  | Postulate -> "postulate"
  | Primitive -> "primitive"
  | Datatype -> "data type"
  | Record -> "record"
  | Constructor -> "constructor"
  | Field -> "field"
  | Macro -> "macro"
  | Pattern_synonym -> "pattern synonym"
  | Generalizable -> "generalizable variable"
  | Variable -> "bound variable"
  | Module -> "module"
  | Sort -> "sort"
  | Literal -> "literal"

let max_members = 8

let hover occurrence =
  let symbol = occurrence.symbol in
  let buffer = Buffer.create 256 in
  let add = Buffer.add_string buffer in
  add "```agda\n";
  (match (symbol.kind, symbol.type_) with
  | Module, _ ->
      add "module ";
      add symbol.qualified
  | Datatype, Some type_ ->
      add "data ";
      add (signature symbol.name type_)
  | Record, Some type_ ->
      add "record ";
      add (signature symbol.name type_)
  | _, Some type_ -> add (signature symbol.name type_)
  | _, None -> add symbol.name);
  add "\n```\n\n**";
  add (caption_kind symbol.kind);
  add "**";
  (match symbol.relation with
  | Constructor_of parent | Field_of parent ->
      add " of `";
      add parent;
      add "`"
  | Unrelated | Constructors _ | Fields _ -> ());
  (match symbol.kind with
  | Variable | Literal | Module -> ()
  | _ ->
      add " \xc2\xb7 `";
      add symbol.qualified;
      add "`");
  (match symbol.module_name with
  | Some name when symbol.kind <> Module && symbol.kind <> Variable ->
      add " \xc2\xb7 module `";
      add name;
      add "`"
  | Some _ | None -> ());
  let rec builtins = function
    | [] -> ()
    | builtin :: rest ->
        (* A primitive is bound under its own name. *)
        if String.equal builtin symbol.name then (
          add " \xc2\xb7 `primitive ";
          add builtin;
          add "`")
        else (
          add " \xc2\xb7 `{-# BUILTIN ";
          add builtin;
          add " #-}`");
        builtins rest
  in
  builtins symbol.builtins;
  (match symbol.site with
  | Some site -> (
      match builtin_module ~path:site.path with
      | Some _ -> add " \xc2\xb7 embedded builtin module"
      | None -> ())
  | None -> (
      match symbol.kind with
      | Variable | Literal -> ()
      | _ -> add " \xc2\xb7 provided by the checker"));
  let members title members =
    if members <> [] then (
      add "\n\n";
      add title;
      add ":\n```agda\n";
      let shown = List.filteri (fun index _ -> index < max_members) members in
      let column =
        List.fold_left
          (fun widest member -> max widest (width member.member_name))
          0 shown
      in
      let rec rows = function
        | [] -> ()
        | member :: rest ->
            add member.member_name;
            (match member.member_type with
            | Some type_ ->
                add (String.make (column - width member.member_name) ' ');
                add " : ";
                add type_
            | None -> ());
            add "\n";
            rows rest
      in
      rows shown;
      add "```";
      let hidden = List.length members - List.length shown in
      if hidden > 0 then
        add (Printf.sprintf "\n\n\xe2\x80\xa6 and %d more" hidden))
  in
  (match symbol.relation with
  | Constructors list -> members "Constructors" list
  | Fields list -> members "Fields" list
  | Unrelated | Constructor_of _ | Field_of _ -> ());
  (match Option.bind symbol.site documentation with
  | Some text ->
      add "\n\n---\n\n";
      add text
  | None -> ());
  Buffer.contents buffer
