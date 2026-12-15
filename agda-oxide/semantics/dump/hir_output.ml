type error = Output_limit | Node_limit | Depth_limit

let error_message = function
  | Output_limit -> "HIR dump exceeded its byte limit"
  | Node_limit -> "HIR dump exceeded its node limit"
  | Depth_limit -> "HIR dump exceeded its depth limit"

exception Limit of error

type output = {
  checked : Check.t;
  text : Build.t;
  max_bytes : int;
  max_depth : int;
  mutable nodes : int;
  occurrences : int array;
  meta_ordinals : (int, int) Hashtbl.t;
  pending_metas : int Queue.t;
}

let visit out depth =
  if depth > out.max_depth then raise_notrace (Limit Depth_limit);
  if out.nodes = 0 then raise_notrace (Limit Node_limit);
  out.nodes <- out.nodes - 1

let reserve out length =
  if length > out.max_bytes - Build.length out.text then
    raise_notrace (Limit Output_limit)

let add out text =
  reserve out (String.length text);
  Build.append out.text text

let int out value = add out (string_of_int value)
let bool out (value @ shared) = add out (if value then "true" else "false")
let space out = add out " "

let formatting_control scalar =
  (scalar >= 0x80 && scalar <= 0x9f)
  || scalar = 0x061c
  || (scalar >= 0x200b && scalar <= 0x200f)
  || (scalar >= 0x2028 && scalar <= 0x202e)
  || (scalar >= 0x2060 && scalar <= 0x206f)
  || scalar = 0xfeff

let quote_slice out text ~start ~length =
  let stop = start + length in
  reserve out length;
  add out "\"";
  let append_pending first last =
    if last > first then (
      reserve out (last - first);
      Build.append_slice out.text text ~start:first ~length:(last - first))
  in
  let rec scan first offset =
    if offset = stop then append_pending first offset
    else
      let byte = String.unsafe_get text offset in
      let escaped width escape =
        append_pending first offset;
        add out escape;
        let next = offset + width in
        scan next next
      in
      match byte with
      | '"' -> escaped 1 "\\\""
      | '\\' -> escaped 1 "\\\\"
      | '\n' -> escaped 1 "\\n"
      | '\r' -> escaped 1 "\\r"
      | '\t' -> escaped 1 "\\t"
      | _ ->
          let code = Char.code byte in
          if code < 0x20 || code = 0x7f then
            escaped 1 (Printf.sprintf "\\x%02x" code)
          else if code < 0x80 then scan first (offset + 1)
          else
            let scalar = Utf8.decode text ~offset in
            if scalar.#scalar < 0 || scalar.#width > stop - offset then
              escaped 1 (Printf.sprintf "\\x%02x" code)
            else if formatting_control scalar.#scalar then
              escaped scalar.#width (Printf.sprintf "\\u{%x}" scalar.#scalar)
            else scan first (offset + scalar.#width)
  in
  scan start start;
  add out "\""

let quote out text = quote_slice out text ~start:0 ~length:(String.length text)

let bare_scalar scalar =
  if scalar < 0x80 then
    (scalar >= 0x41 && scalar <= 0x5a)
    || (scalar >= 0x61 && scalar <= 0x7a)
    || (scalar >= 0x30 && scalar <= 0x39)
    || scalar = 0x2d || scalar = 0x2e || scalar = 0x5f || scalar = 0x27
  else
    (not (formatting_control scalar || Utf8.is_space scalar))
    && scalar <> 0x03bb
    && (scalar < 0x2190 || scalar > 0x21ff)
    && scalar <> 0x27e8 && scalar <> 0x27e9

let name_slice out text ~start ~length =
  reserve out length;
  let stop = start + length in
  let rec bare offset =
    if offset = stop then true
    else
      let decoded = Utf8.decode text ~offset in
      decoded.#scalar >= 0
      && decoded.#width <= stop - offset
      && bare_scalar decoded.#scalar
      && bare (offset + decoded.#width)
  in
  if length > 0 && text.[start] <> '.' && bare start then
    Build.append_slice out.text text ~start ~length
  else quote_slice out text ~start ~length

let name out text = name_slice out text ~start:0 ~length:(String.length text)

let reference out sigil id =
  add out sigil;
  name out (Check.Hir.global_name out.checked id);
  let occurrence = out.occurrences.(id) in
  if occurrence > 1 then (
    add out "#";
    int out occurrence)

let def out (id @ shared) = reference out "@" id
let con out (id @ shared) = reference out "#" id

let numbered out sigil index =
  add out sigil;
  int out index

let meta out id =
  let ordinal =
    match Hashtbl.find_opt out.meta_ordinals id with
    | Some ordinal -> ordinal
    | None ->
        let ordinal = Hashtbl.length out.meta_ordinals in
        Hashtbl.add out.meta_ordinals id ordinal;
        Queue.add id out.pending_metas;
        ordinal
  in
  numbered out "?" ordinal

let binding out (binder : Core.binder) annotation =
  let opening, closing =
    match binder.visibility with
    | Explicit -> ("(", ")")
    | Implicit -> ("{", "}")
    | Instance -> ("{{", "}}")
  in
  add out opening;
  if binder.irrelevant then add out ".";
  name out binder.name;
  annotation ();
  add out closing

let literal out (node : Core.literal) =
  match node with
  | Nat number -> int out number
  | Wide_nat number -> add out (Core.Wide.to_string number)
  | Float x ->
      add out "float[";
      add out (Core.float_text x);
      add out "]"
  | Text (bytes, start) -> quote out (Core.text_contents bytes start)
  | Character code ->
      add out "char[";
      int out code;
      add out "]"
  | Word { high; low } ->
      add out "word64[";
      add out (Core.word_text ~high ~low);
      add out "]"
  | Name (Defined_name id | Refixed_name (id, _)) ->
      add out "name[";
      int out id;
      add out "]"
  | Name (Copied_name { spelling; stamp; _ }) ->
      add out "name[";
      quote out spelling;
      add out " ";
      int out stamp;
      add out "]"
  | Metavariable id ->
      add out "meta[";
      int out id;
      add out "]"

let occurrences checked count max_bytes =
  let names = Hashtbl.create ~random:true (min count 128) in
  let remaining = ref max_bytes in
  Array.init count (fun id ->
      let name = Check.Hir.global_name checked id in
      if id >= Check.Hir.first_definition then (
        let bytes = String.length name in
        if bytes > !remaining then raise_notrace (Limit Output_limit);
        remaining := !remaining - bytes);
      let ordinal = 1 + Option.value (Hashtbl.find_opt names name) ~default:0 in
      Hashtbl.replace names name ordinal;
      ordinal)

let byte_limit = 1024 * 1024
let node_limit = 200_000
let depth_limit = 256

let create checked count ~max_bytes ~max_nodes ~max_depth =
  {
    checked;
    text = Build.create ~initial_capacity:(min 4096 max_bytes) ~limit:max_bytes;
    max_bytes;
    max_depth;
    nodes = max_nodes;
    occurrences = occurrences checked count max_bytes;
    pending_metas = Queue.create ();
    meta_ordinals = Hashtbl.create 32;
  }
