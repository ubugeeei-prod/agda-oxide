type position = #{ line : int; character : int }

type t = {
  bytes : string;
  boundaries : int array;
  checkpoints : int array;
  columns : int array;
}

exception Resource_exhausted

let stride = 64

(* Between two lines store finish + next + 1, where finish is the content
   end and next is the following line start. This is twice next for LF or
   CR and one less for CRLF. The first entry is zero. A final entry at
   twice (length + 1) supplies the last content end, including at empty EOF.
   Even this largest entry fits in an int for Sys.max_string_length. *)
let lines index = Array.length index.boundaries - 1
let[@inline always] line_start index line = (index.boundaries.(line) + 1) lsr 1

let[@inline always] line_end index line =
  (index.boundaries.(line + 1) lsr 1) - 1

let line_ending bytes position =
  bytes.[position] = '\n' || bytes.[position] = '\r'

let ending_width bytes position =
  if
    bytes.[position] = '\r'
    && position + 1 < String.length bytes
    && bytes.[position + 1] = '\n'
  then 2
  else 1

let[@inline always] printable_run bytes start stop =
  if start + 8 <= stop then
    let first = bytes.[start] in
    if first >= ' ' && first < '\x7f' then
      Scan.printable_ascii bytes ~start ~stop ~first:'\r' ~second:'\n'
    else start
  else start

let create ?(max_bytes = 16 * 1024 * 1024) ?(max_lines = 1_000_000) source =
  if max_bytes < 0 || max_lines < 0 then
    invalid_arg "Index.create: negative limit";
  let max_lines = min max_lines (Sys.max_array_length - 1) in
  let bytes = Source.bytes source in
  if String.length bytes > max_bytes || max_lines = 0 then
    raise Resource_exhausted;
  let count = ref 1 in
  let offset = ref 0 in
  let length = String.length bytes in
  while !offset < length do
    let ending =
      Scan.either bytes '\r' '\n' ~start:!offset ~length:(length - !offset)
    in
    if ending = length then offset := length
    else (
      if !count = max_lines then raise Resource_exhausted;
      incr count;
      offset := ending + ending_width bytes ending)
  done;
  let boundaries = Array.make (!count + 1) 0 in
  boundaries.(!count) <- (length + 1) lsl 1;
  let checkpoints = Array.make ((length / stride) + 1) 0 in
  let columns = Array.make (Array.length checkpoints) 0 in
  let next_checkpoint = ref 1 in
  let line = ref 0 in
  let column = ref 0 in
  offset := 0;
  while !offset < length do
    let boundary = !next_checkpoint * stride in
    let run_end = printable_run bytes !offset (min length boundary) in
    (if run_end <> !offset then (
       column := !column + (run_end - !offset);
       offset := run_end)
     else
       let ending = line_ending bytes !offset in
       let decoded = Utf8.decode bytes ~offset:!offset in
       let next =
         !offset + if ending then ending_width bytes !offset else decoded.#width
       in
       if boundary < next then (
         checkpoints.(!next_checkpoint) <- !offset;
         columns.(!next_checkpoint) <- !column;
         incr next_checkpoint);
       if ending then (
         incr line;
         boundaries.(!line) <- !offset + next + 1;
         column := 0)
       else column := !column + if decoded.#scalar > 0xffff then 2 else 1;
       offset := next);
    if boundary = !offset then (
      checkpoints.(!next_checkpoint) <- !offset;
      columns.(!next_checkpoint) <- !column;
      incr next_checkpoint)
  done;
  { bytes; boundaries; checkpoints; columns }

let[@zero_alloc] position index ~offset =
  if offset < 0 || offset > String.length index.bytes then
    invalid_arg "Index.position: invalid offset";
  (* Line zero always starts at or before a valid offset. *)
  let low = ref 1 in
  let high = ref (lines index) in
  let key = offset lsl 1 in
  while !low < !high do
    let middle = !low + ((!high - !low) / 2) in
    if index.boundaries.(middle) <= key then low := middle + 1
    else high := middle
  done;
  let line = !low - 1 in
  let start = line_start index line in
  let finish = line_end index line in
  let target = if offset < finish then offset else finish in
  let block = target / stride in
  let use_checkpoint = index.checkpoints.(block) >= start in
  let cursor =
    ref (if use_checkpoint then index.checkpoints.(block) else start)
  in
  let character = ref (if use_checkpoint then index.columns.(block) else 0) in
  let advancing = ref true in
  while !advancing && !cursor < target do
    let decoded = Utf8.decode index.bytes ~offset:!cursor in
    if decoded.#width > target - !cursor then advancing := false
    else (
      cursor := !cursor + decoded.#width;
      character := !character + if decoded.#scalar > 0xffff then 2 else 1)
  done;
  #{ line; character = !character }

let[@inline always] resolve_offset index ~clamp ~line ~character =
  if line < 0 || line >= lines index || character < 0 then
    invalid_arg "Index.byte_offset: invalid position";
  let start = line_start index line in
  let finish = line_end index line in
  (* Checkpoint zero already matches every valid first-line column. *)
  let low = ref (max 1 ((start + stride - 1) / stride)) in
  let high = ref ((finish / stride) + 1) in
  while !low < !high do
    let middle = !low + ((!high - !low) / 2) in
    if index.columns.(middle) <= character then low := middle + 1
    else high := middle
  done;
  let block = !low - 1 in
  let use_checkpoint = index.checkpoints.(block) >= start in
  let cursor =
    ref (if use_checkpoint then index.checkpoints.(block) else start)
  in
  let units = ref (if use_checkpoint then index.columns.(block) else 0) in
  while !cursor < finish && !units < character do
    let decoded = Utf8.decode index.bytes ~offset:!cursor in
    let width = if decoded.#scalar > 0xffff then 2 else 1 in
    if width > character - !units then
      invalid_arg "Index.byte_offset: split UTF-16 scalar";
    units := !units + width;
    cursor := !cursor + decoded.#width
  done;
  if (not clamp) && !units <> character then
    invalid_arg "Index.byte_offset: column outside line";
  !cursor

let[@zero_alloc] byte_offset index ~line ~character =
  resolve_offset index ~clamp:false ~line ~character

let[@zero_alloc] byte_offset_clamped index ~line ~character =
  resolve_offset index ~clamp:true ~line ~character

let rec prefix_line bytes ~length ~limit offset remaining =
  if remaining = 0 then This offset
  else
    let ending =
      Scan.either bytes '\r' '\n' ~start:offset ~length:(limit - offset)
    in
    if ending = length then
      invalid_arg "Index.byte_offset_prefix: line outside source"
    else if ending = limit then Null
    else if bytes.[ending] = '\r' && ending + 1 = limit && limit < length then
      (* A CR at the window edge needs the next byte to place the line start. *)
      Null
    else
      prefix_line bytes ~length ~limit
        (ending + ending_width bytes ending)
        (remaining - 1)

let rec prefix_column bytes ~length ~limit ~decode_before offset remaining =
  if remaining = 0 then Some offset
  else if offset = limit then if limit = length then Some offset else None
  else
    let first = bytes.[offset] in
    if first = '\r' || first = '\n' then Some offset
    else if first < '\x80' then
      let stop = offset + min remaining (limit - offset) in
      let next =
        if stop - offset >= 8 && bytes.[offset + 1] < '\x80' then
          max (offset + 1) (printable_run bytes offset stop)
        else offset + 1
      in
      prefix_column bytes ~length ~limit ~decode_before next
        (remaining - (next - offset))
    else
      let decoded =
        if offset < decode_before then Utf8.decode bytes ~offset
        else Utf8.decode_prefix bytes ~offset ~limit
      in
      if decoded.#width = 0 then None
      else
        let units = if decoded.#scalar > 0xffff then 2 else 1 in
        if units > remaining then
          invalid_arg "Index.byte_offset_prefix: split UTF-16 scalar"
        else
          prefix_column bytes ~length ~limit ~decode_before
            (offset + decoded.#width) (remaining - units)

let byte_offset_prefix source ~max_bytes ~line ~character =
  if max_bytes < 0 || line < 0 || character < 0 then
    invalid_arg "Index.byte_offset_prefix: invalid position or budget";
  let bytes = Source.bytes source in
  let length = String.length bytes in
  let limit = min length max_bytes in
  match prefix_line bytes ~length ~limit 0 line with
  | Null -> None
  | This offset ->
      let decode_before = if limit < length then limit - 3 else limit in
      prefix_column bytes ~length ~limit ~decode_before offset character
