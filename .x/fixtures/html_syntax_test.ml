let describe, require = Test.(describe, require)

(* The owned cases of the Ag2O-only [--html-syntax] extension. Pinned Agda
   cannot read them, so they live outside the oracle's inventories. Each
   case names its outcome in a header after the pragma: [-- expect: accept]
   or [-- expect: reject] with [-- error: fragment] of the first diagnostic,
   and optionally [-- at: line:column] where that diagnostic starts. *)
type expectation = Accept | Reject of { error : string; at : string option }

let field prefix lines =
  List.find_map
    (fun line ->
      if String.starts_with ~prefix line then
        Some
          (String.sub line (String.length prefix)
             (String.length line - String.length prefix))
      else None)
    lines

let expectation path =
  let lines =
    String.split_on_char '\n'
      (In_channel.with_open_bin path In_channel.input_all)
  in
  match field "-- expect: " lines with
  | Some "accept" -> Accept
  | Some "reject" -> (
      match field "-- error: " lines with
      | Some error -> Reject { error; at = field "-- at: " lines }
      | None -> Test.fail (path ^ ": a rejected case needs -- error:"))
  | _ -> Test.fail (path ^ ": expected -- expect: accept or reject")

let libraries = [ "prelude"; "signals"; "ui" ]

let check executable root path =
  Exec.run ~timeout:60. ~max_output:1_048_576
    ([
       executable;
       "check";
       "--safe";
       "--diagnostics";
       "compact";
       "--color";
       "never";
     ]
    @ List.concat_map
        (fun library -> [ "--include"; Filename.concat root library ])
        libraries
    @ [ path ])

let () =
  match Array.to_list Sys.argv with
  | [ _; executable; root ] ->
      let executable = Exec.absolute executable in
      describe "html syntax cases" @@ fun it ->
      List.iter
        (fun group ->
          let directory = Filename.concat "html_syntax" group in
          Sys.readdir directory |> Array.to_list |> List.sort String.compare
          |> List.filter (fun name -> Filename.check_suffix name ".agda")
          |> List.iter (fun name ->
                 let path = Filename.concat directory name in
                 match expectation path with
                 | Accept ->
                     it ("should accept " ^ path) (fun () ->
                         let result = check executable root path in
                         require
                           (result.status = Exec.Exited 0)
                           (Printf.sprintf "%s was rejected:\n%s%s" path
                              result.stdout result.stderr))
                 | Reject { error; at } ->
                     it ("should reject " ^ path) (fun () ->
                         let result = check executable root path in
                         require
                           (result.status = Exec.Exited 1)
                           (Printf.sprintf "%s was not rejected:\n%s%s" path
                              result.stdout result.stderr);
                         let first =
                           match String.split_on_char '\n' result.stderr with
                           | first :: _ -> first
                           | [] -> ""
                         in
                         require
                           (Test.contains first error)
                           (Printf.sprintf "%s: expected %S in %S" path error
                              first);
                         Option.iter
                           (fun at ->
                             let prefix = path ^ ":" ^ at ^ ": " in
                             require
                               (String.starts_with ~prefix first)
                               (Printf.sprintf
                                  "%s: expected the diagnostic at %s in %S" path
                                  at first))
                           at)))
        [ "accept"; "reject" ]
  | _ -> Test.fail "expected the checker executable and the library root"
