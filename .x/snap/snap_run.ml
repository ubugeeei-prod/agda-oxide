let usage =
  "Usage: x snap <list | review [PATH] | accept PATH | reject PATH>\n\
   Review staged snapshots and explicitly accept or reject one path.\n"

(* Unicode 18.0.0 controls, separators, format characters, and default
   ignorables. Keep invisible formatting explicit when reviewing a change.
   See unicode_license.txt for the source and notice. *)
let unicode_control scalar =
  let between low high = low <= scalar && scalar <= high in
  match scalar with
  | 0x00ad | 0x034f | 0x061c | 0x06dd | 0x070f | 0x08e2 | 0x3164 | 0xfeff
  | 0xffa0 | 0x110bd | 0x110cd ->
      true
  | _ ->
      between 0x0080 0x009f || between 0x0600 0x0605 || between 0x0890 0x0891
      || between 0x115f 0x1160 || between 0x17b4 0x17b5 || between 0x180b 0x180f
      || between 0x200b 0x200f || between 0x2028 0x202e || between 0x2060 0x206f
      || between 0xfe00 0xfe0f || between 0xfff0 0xfffb
      || between 0x13430 0x1343f || between 0x1bca0 0x1bca3
      || between 0x1d173 0x1d17a || between 0xe0000 0xe0fff

let escaped text first stop =
  let output = Buffer.create (stop - first) in
  let rec append offset =
    if offset < stop then
      let decoded = Utf8.decode text ~offset in
      let width = decoded.#width in
      (* Decode from the original text so clipping never splits a scalar. *)
      if width <= stop - offset then (
        (match decoded.#scalar with
        | 0x5c -> Buffer.add_string output "\\\\"
        | 0x09 -> Buffer.add_string output "\\t"
        | 0x0d -> Buffer.add_string output "\\r"
        | 0x0a -> Buffer.add_string output "\\n"
        | scalar when scalar < 0x20 || scalar = 0x7f ->
            Printf.bprintf output "\\x%02x" (Char.code text.[offset])
        | scalar when scalar >= 0x80 && unicode_control scalar ->
            Printf.bprintf output "\\u{%x}" scalar
        | _ -> Buffer.add_substring output text offset width);
        append (offset + width))
  in
  append first;
  Buffer.contents output

let printable text = escaped text 0 (String.length text)

let next_line text first =
  match String.index_from_opt text first '\n' with
  | Some newline -> newline + 1
  | None -> String.length text

let previous_line text stop =
  let last = if text.[stop - 1] = '\n' then stop - 2 else stop - 1 in
  match String.rindex_from_opt text last '\n' with
  | Some newline -> newline + 1
  | None -> 0

let equal_line before first stop after first_after stop_after =
  let length = stop - first in
  let rec equal offset =
    offset = length
    || before.[first + offset] = after.[first_after + offset]
       && equal (offset + 1)
  in
  length = stop_after - first_after && equal 0

let shared_prefix before after =
  let stop = min (String.length before) (String.length after) in
  let rec advance first =
    if first = stop then first
    else
      let before_end = next_line before first in
      let after_end = next_line after first in
      if equal_line before first before_end after first after_end then
        advance before_end
      else first
  in
  advance 0

let shared_suffix before after prefix =
  let rec retreat before_end after_end =
    if before_end = prefix || after_end = prefix then (before_end, after_end)
    else
      let before_start = previous_line before before_end in
      let after_start = previous_line after after_end in
      if equal_line before before_start before_end after after_start after_end
      then retreat before_start after_start
      else (before_end, after_end)
  in
  retreat (String.length before) (String.length after)

let print_lines marker text first stop limit ~omitted =
  let rec print first remaining =
    if first = stop then ()
    else if remaining = 0 then (if omitted <> "" then print_endline omitted)
    else
      let next = next_line text first in
      let newline = text.[next - 1] = '\n' in
      let ending = if newline then next - 1 else next in
      let shown = min ending (first + 160) in
      Printf.printf "%c %s%s\n" marker (escaped text first shown)
        (if shown < ending then " ... [line truncated]" else "");
      if not newline then print_endline "  \\ No newline at end of file";
      print next (remaining - 1)
  in
  print first limit

let print_review path ({ Snap.before; after } : Snap.proposal) =
  let path = printable path in
  let before_bytes = Option.value ~default:"" before in
  Printf.printf "--- %s%s\n+++ %s\n" path
    (if Option.is_none before then " (new snapshot)" else "")
    path;
  let prefix = shared_prefix before_bytes after in
  let before_end, after_end = shared_suffix before_bytes after prefix in
  if prefix = before_end && prefix = after_end then
    print_endline "  (no changed lines)"
  else
    let context = 2 in
    let rec context_start start = function
      | 0 -> start
      | _ when start = 0 -> 0
      | remaining ->
          context_start (previous_line before_bytes start) (remaining - 1)
    in
    print_lines ' ' before_bytes
      (context_start prefix context)
      prefix context ~omitted:"";
    print_lines '-' before_bytes prefix before_end 8
      ~omitted:"  ... [more removed lines]";
    print_lines '+' after prefix after_end 8 ~omitted:"  ... [more added lines]";
    print_lines ' ' after after_end (String.length after) context ~omitted:""

let show_pending ~directory ~limit show =
  match Snap.pending ~directory with
  | [] -> print_endline "No pending snapshots."
  | paths ->
      List.iter show (List.take limit paths);
      let omitted = List.length paths - limit in
      if omitted > 0 then
        Printf.printf "  ... [%d more %s]\n" omitted
          (if omitted = 1 then "proposal" else "proposals")

let run root arguments =
  let directory = Snap.store ~root in
  let review path =
    match Snap.read ~directory ~path with
    | Some proposal -> print_review path proposal
    | None -> failwith (path ^ ": no pending proposal")
  in
  match arguments with
  | [ "list" ] ->
      show_pending ~directory ~limit:64 (fun path ->
          print_endline (printable path));
      0
  | [ "review" ] ->
      show_pending ~directory ~limit:4 review;
      0
  | [ "review"; path ] ->
      review path;
      0
  | [ "accept"; path ] ->
      Snap.accept ~directory ~root ~path;
      Printf.printf "Accepted %s\n" (printable path);
      0
  | [ "reject"; path ] ->
      Snap.discard ~directory ~path;
      Printf.printf "Rejected %s\n" (printable path);
      0
  | [ ("help" | "--help" | "-h") ] ->
      print_string usage;
      0
  | _ ->
      prerr_string usage;
      2

let () =
  let report message =
    Printf.eprintf "snap: %s\n" (printable message);
    1
  in
  let status =
    try run (Sys.getcwd ()) (Array.to_list Sys.argv |> List.tl) with
    | Failure message | Invalid_argument message | Sys_error message ->
        report message
    | Unix.Unix_error (error, operation, path) ->
        report
          (Printf.sprintf "%s %s: %s" operation path (Unix.error_message error))
  in
  exit status
