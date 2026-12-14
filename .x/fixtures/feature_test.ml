let describe, require = Test.(describe, require)
let failf = Test.failf

(* Dune runs this suite in two steps that [verify feature-rules] generates from
   the case inventory. [case] records agx's outcome for one owned feature case,
   so only changed cases and their imported siblings are checked again.
   [chapter] applies the parity gate to a chapter's outcomes and compares them
   with the chapter's snapshot, which is cheap to repeat. *)
let () =
  describe "owned feature cases" @@ fun it ->
  let ok = function Ok value -> value | Error message -> Test.fail message in
  let read path = In_channel.with_open_bin path In_channel.input_all in
  match Array.to_list Sys.argv with
  | [ _; "case"; agx; root; path; output ] ->
      it ("should record agx's outcome for " ^ path) (fun () ->
          let case =
            ok (Feature_case.parse ~path (read (Filename.concat root path)))
          in
          let file = Filename.concat root path in
          let result =
            Fixture_run.run ~ag2o:agx
              (("check" :: Fixture_run.plain_diagnostics)
              @ [ "--include"; root; file ])
          in
          let exit =
            match Fixture_run.exit_code result with
            | Ok code -> code
            | Error reason -> failf "%s: agx %s" file reason
          in
          let diagnostics =
            Feature_case.first_line ~prefix:(root ^ "/") result.stderr
          in
          let outcome =
            match Feature_case.classify ~exit ~diagnostics with
            | Some outcome -> outcome
            | None ->
                failf "%s: infrastructure failure: agx exited with %d\n%s" file
                  exit result.stderr
          in
          let record =
            {
              Feature_case.case_name = case.name;
              expected =
                (match case.expectation with
                | Accept -> `Accept
                | Reject _ -> `Reject);
              outcome;
              diagnostic = (if outcome = Accepted then "" else diagnostics);
            }
          in
          Out_channel.with_open_bin output (fun channel ->
              output_string channel (Feature_case.render record)))
  | _ :: "chapter" :: directory :: known :: outcomes ->
      let chapter =
        match
          List.find_opt
            (fun chapter -> Feature_case.directory chapter = directory)
            Feature_case.chapters
        with
        | Some chapter -> chapter
        | None -> Test.fail ("unknown feature chapter " ^ directory)
      in
      let text = String.concat "" (List.map read outcomes) in
      let records = ok (Feature_case.parse_records text) in
      it "should never accept a module that pinned Agda rejects unless listed"
        (fun () ->
          match
            Feature_case.parity chapter
              (ok (Feature_case.parse_known (read known)))
              records
          with
          | [] -> ()
          | problems -> Test.fail (String.concat "\n" problems));
      it "should match the chapter's outcome snapshot" (fun () ->
          let file = ".snap/feature_" ^ directory ^ ".snap" in
          Snap.check ~file:("../" ^ file) ~path:(".x/fixtures/" ^ file) text)
  | _ -> require false "expected case or chapter arguments"
