(* The verdict on one checked file, and its row in a fixture's outcomes. *)

type outcome =
  | Accepted
  | Rejected
  | Resource
  | Io
  | Internal
  | Timeout
  | Output_limit
  | Process_failure

let outcomes =
  [
    Accepted;
    Rejected;
    Resource;
    Io;
    Internal;
    Timeout;
    Output_limit;
    Process_failure;
  ]

let label = function
  | Accepted -> "accepted"
  | Rejected -> "rejected"
  | Resource -> "resource"
  | Io -> "io"
  | Internal -> "internal"
  | Timeout -> "timeout"
  | Output_limit -> "output_limit"
  | Process_failure -> "process_failure"

let decimal ~minimum text =
  match int_of_string_opt text with
  | Some n when n >= minimum -> Int.to_string n = text
  | _ -> false

(* The warnings that an accepted check printed: one compact diagnostic per
   line, each at a position in the checked file. Any other text on standard
   error is not a warning. *)
let warnings file stderr =
  let warning line =
    String.starts_with ~prefix:(file ^ ":") line
    &&
    let rest =
      String.sub line (String.length file)
        (String.length line - String.length file)
    in
    match String.split_on_char ':' rest with
    | "" :: line :: column :: _ ->
        decimal ~minimum:1 line && decimal ~minimum:1 column
        && String.starts_with
             ~prefix:(":" ^ line ^ ":" ^ column ^ ": warning: ")
             rest
    | _ -> false
  in
  match List.rev (String.split_on_char '\n' stderr) with
  | "" :: lines when List.for_all warning lines -> Some (List.rev lines)
  | _ -> None

(* A single invocation checks one file. Require the complete line emitted by
   Cli.check_summary before counting a zero exit as a completed check. *)
let checked_summary file stdout =
  let prefix = "checked " ^ file ^ " (" and suffix = " definitions)\n" in
  let start = String.length prefix in
  let length = String.length stdout - start - String.length suffix in
  length > 0
  && String.starts_with ~prefix stdout
  && String.ends_with ~suffix stdout
  && decimal ~minimum:0 (String.sub stdout start length)

let classify file (result : Exec.result) =
  match result.status with
  | Exited 0 ->
      if
        warnings file result.stderr <> None
        && checked_summary file result.stdout
      then Accepted
      else Process_failure
  | Exited 1 -> Rejected
  | Exited 3 -> Resource
  | Exited 4 -> Io
  | Exited 70 -> Internal
  | Timed_out -> Timeout
  | Exited _ | Signaled _ -> Process_failure

let capture name text =
  if Utf8.valid text then [ (name, Json.string text) ]
  else
    let digits = "0123456789abcdef" in
    let hex =
      String.init
        (2 * String.length text)
        (fun index ->
          let byte = Char.code text.[index / 2] in
          digits.[if index mod 2 = 0 then byte lsr 4 else byte land 15])
    in
    [ (name, Json.null); (name ^ "_hex", Json.string hex) ]

(* A row records whether the file was accepted and, separately, the warnings
   that an accepted check printed, so that they can be compared with Agda's. *)
let row file outcome status stdout stderr =
  let code, signal =
    match status with
    | Some (Exec.Exited code) -> (Json.int code, Json.null)
    | Some (Exec.Signaled signal) -> (Json.null, Json.int signal)
    | Some Exec.Timed_out | None -> (Json.null, Json.null)
  in
  let accepted = outcome = Accepted in
  let warnings =
    if accepted then Option.value (warnings file stderr) ~default:[] else []
  in
  Json.object_
    ([
       ("file", Json.string file);
       ("outcome", Json.string (label outcome));
       ("accepted", Json.bool accepted);
       ("warnings", Json.array (List.map Json.string warnings));
       ("code", code);
       ("signal", signal);
     ]
    @ capture "stdout" stdout @ capture "stderr" stderr)

(* Accepted files that printed warnings. *)
let warned (outcome, json) =
  outcome = Accepted
  &&
  match Json.member json "warnings" with
  | Some (Json.Array (_ :: _)) -> true
  | _ -> false

(* Both collection and snapshot comparison account for every process exit.
   A resource limit or failed execution never counts as a source rejection. *)
module Counts = struct
  type t = { outcomes : (outcome, int) Hashtbl.t; mutable with_warnings : int }

  let create () =
    { outcomes = Hashtbl.create (List.length outcomes); with_warnings = 0 }

  let get counts outcome =
    Option.value ~default:0 (Hashtbl.find_opt counts.outcomes outcome)

  let add counts ((outcome, _) as row) =
    Hashtbl.replace counts.outcomes outcome (get counts outcome + 1);
    if warned row then counts.with_warnings <- counts.with_warnings + 1

  let incomplete counts total =
    total - get counts Accepted - get counts Rejected
end
