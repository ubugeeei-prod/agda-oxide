(* Ag2o runs of owned fixtures for the fixture tests: plain diagnostics, a
   time and output bound for runaway checks, and paths relative to the
   fixture root. *)

let timeout = 60.
let max_output = 1_048_576
let plain_diagnostics = [ "--diagnostics"; "compact"; "--color"; "never" ]

let run ~ag2o arguments =
  Exec.run ~timeout ~max_output (Exec.absolute ag2o :: arguments)

let exit_code (result : Exec.result) =
  match result.status with
  | Exec.Exited code -> Ok code
  | Exec.Timed_out -> Error (Printf.sprintf "timed out after %.0f s" timeout)
  | Exec.Signaled signal -> Error (Printf.sprintf "stopped by signal %d" signal)

let without_prefix ~prefix text =
  let buffer = Buffer.create (String.length text) in
  let length = String.length prefix in
  let rec copy from =
    if from >= String.length text then ()
    else if
      length > 0
      && from + length <= String.length text
      && String.sub text from length = prefix
    then copy (from + length)
    else (
      Buffer.add_char buffer text.[from];
      copy (from + 1))
  in
  copy 0;
  Buffer.contents buffer
