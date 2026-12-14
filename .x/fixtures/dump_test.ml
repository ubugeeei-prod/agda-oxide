let describe, require = Test.(describe, require)
let failf = Test.failf

(* [verify dump-rules] generates one run per owned fixture and dump kind. It
   records one ag2o dump of the fixture, its exit status, the dump and any
   diagnostic, with the fixture root removed from paths, and compares the
   record with the fixture's snapshot below .snap/<kind>/<group>/. *)
let () =
  describe "owned fixture dumps" @@ fun it ->
  match Array.to_list Sys.argv with
  | [ _; dump; agx; root; relative; includes; snapshot ] ->
      it
        ("should match the " ^ dump ^ " dump of " ^ relative)
        (fun () ->
          let file = Filename.concat root relative in
          let includes =
            String.split_on_char ':' includes
            |> List.concat_map (fun directory ->
                   [ "--include"; Filename.concat root directory ])
          in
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
          let relative_paths =
            Fixture_run.without_prefix ~prefix:(root ^ "/")
          in
          let record =
            Printf.sprintf "== %s\nexit %d\n%s%s" relative exit
              (relative_paths result.stdout)
              (relative_paths result.stderr)
          in
          let file = ".snap/" ^ snapshot in
          Snap.check ~file:("../" ^ file) ~path:(".x/fixtures/" ^ file) record)
  | _ -> require false "expected a dump kind, ag2o, a fixture and a snapshot"
