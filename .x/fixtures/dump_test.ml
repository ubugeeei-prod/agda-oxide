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
          let timeout = 60. in
          let result =
            Exec.run ~timeout ~max_output:1_048_576
              ([
                 Exec.absolute agx;
                 "dump";
                 dump;
                 "--diagnostics";
                 "compact";
                 "--color";
                 "never";
               ]
              @ includes @ [ file ])
          in
          let exit =
            match result.status with
            | Exec.Exited code -> code
            | Exec.Timed_out ->
                failf "%s: ag2o dump %s timed out after %.0f s" file dump
                  timeout
            | Exec.Signaled signal ->
                failf "%s: ag2o dump %s stopped by signal %d" file dump signal
          in
          (* Diagnostics name the fixture through the sandbox's root. *)
          let prefix = root ^ "/" in
          let relative_paths text =
            let buffer = Buffer.create (String.length text) in
            let length = String.length prefix in
            let rec copy from =
              if from >= String.length text then ()
              else if
                from + length <= String.length text
                && String.sub text from length = prefix
              then copy (from + length)
              else (
                Buffer.add_char buffer text.[from];
                copy (from + 1))
            in
            copy 0;
            Buffer.contents buffer
          in
          let record =
            Printf.sprintf "== %s\nexit %d\n%s%s" relative exit
              (relative_paths result.stdout)
              (relative_paths result.stderr)
          in
          let file = ".snap/" ^ snapshot in
          Snap.check ~file:("../" ^ file) ~path:(".x/fixtures/" ^ file) record)
  | _ -> require false "expected a dump kind, ag2o, a fixture and a snapshot"
