let describe, failf = Test.(describe, failf)

(* Each mode keeps its own ag2o process, output limits and test report. *)
let check ~agx ~root ~relative ~includes (dump, snapshot) =
  describe "owned fixture dumps" @@ fun it ->
  it
    ("should match the " ^ dump ^ " dump of " ^ relative)
    (fun () ->
      let file = Filename.concat root relative in
      let result =
        Fixture_run.run ~ag2o:agx
          (("dump" :: dump :: Fixture_run.plain_diagnostics)
          @ includes @ [ file ])
      in
      let exit =
        match Fixture_run.exit_code result with
        | Ok code -> code
        | Error reason -> failf "%s: ag2o dump %s %s" file dump reason
      in
      (* Diagnostics name the fixture through the sandbox's root. *)
      let relative_paths = Fixture_run.without_prefix ~prefix:(root ^ "/") in
      let record =
        Printf.sprintf "== %s\nexit %d\n%s%s" relative exit
          (relative_paths result.stdout)
          (relative_paths result.stderr)
      in
      let file = ".snap/" ^ snapshot in
      Snap.check ~file:("../" ^ file) ~path:(".x/fixtures/" ^ file) record)

let () =
  match Array.to_list Sys.argv with
  | [
   _; agx; root; relative; directories; kind1; path1; kind2; path2; kind3; path3;
  ] ->
      let includes =
        String.split_on_char ':' directories
        |> List.concat_map (fun directory ->
               [ "--include"; Filename.concat root directory ])
      in
      (* Run the siblings even if an earlier snapshot failed. *)
      let failed = ref false in
      List.iter
        (fun mode ->
          try check ~agx ~root ~relative ~includes mode
          with Failure message ->
            failed := true;
            Printf.eprintf "Error: %s\n%!" message;
            Printexc.print_backtrace stderr)
        [ (kind1, path1); (kind2, path2); (kind3, path3) ];
      if !failed then exit 2
  | _ -> Test.fail "expected ag2o, a fixture and three dump/snapshot pairs"
