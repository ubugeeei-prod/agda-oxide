let describe, assert_eq, raises = Test.(describe, assert_eq, raises)

(* A pinned fixture whose tree need not exist. *)
let example () =
  let manifest =
    Printf.sprintf
      {|{"schema":1,"fixtures":[{"name":"example","path":".x/fixtures/git/example","release":"test","revision":"%s","oracle_version":"2.8.0","notices":{"LICENSE":"none"},"entrypoints":[],"flags":[],"coverage_roots":["src"],"include":["src"]}]}|}
      (String.make 40 'a')
  in
  List.hd (Result.get_ok (Manifest.parse manifest))

let run () =
  describe "corpus checkouts" @@ fun it ->
  it "should reject ignored inputs that the active checker can discover"
    (fun () ->
      Exec.with_directory (fun directory ->
          let git args = Corpus.git ("-C" :: directory :: args) in
          let check libraries =
            Corpus.check_ignored_inputs ~libraries git "example"
          in
          let refuse libraries =
            raises ~expected:"ignored Agda inputs"
              ~matches:(function
                | Failure message ->
                    message = "fixture has ignored Agda inputs: example"
                | _ -> false)
              (fun () -> check libraries)
          in
          let write path text =
            Out_channel.with_open_bin (Filename.concat directory path)
              (fun channel -> output_string channel text)
          in
          ignore (git [ "init"; "-q"; "--template=" ]);
          Sys.mkdir (Filename.concat directory "src") 0o700;
          write ".gitignore" "src/\n";
          write "src/Cached.agdai" "";
          check true;
          write "src/local.agda-lib" "name: local\n";
          refuse true;
          check false;
          List.iter
            (fun suffix ->
              let path = "src/A" ^ suffix in
              write path "module A where\n";
              refuse false;
              Sys.remove (Filename.concat directory path))
            [ ".agda"; ".lagda"; ".lagda.md"; ".lagda.tex" ]));
  it "should reject a file used as a pinned include directory" (fun () ->
      let fixture = example () in
      let path = Sys.executable_name in
      let fixture = { fixture with coverage_includes = [ path ] } in
      let expected = "missing corpus include directory: " ^ path in
      raises ~expected
        ~matches:(function Failure message -> message = expected | _ -> false)
        (fun () ->
          ignore (Corpus.prepare ~libraries:true [ fixture ] [ fixture ])));
  it "should restrict tracked sources to the declared roots and path budget"
    (fun () ->
      let fixture = example () in
      let entry path = "100644 " ^ fixture.revision ^ " 0\t" ^ path ^ "\000" in
      let tracked path = Corpus.tracked_sources fixture (entry path) in
      let path extra =
        let length = 4096 - String.length (fixture.path ^ "/src/.agda") in
        "src/" ^ String.make (length + extra) 'a' ^ ".agda"
      in
      assert_eq
        ~expected:[ Filename.concat fixture.path (path 0) ]
        (tracked (path 0));
      assert_eq ~expected:[] (tracked "src/README.md");
      List.iter
        (fun path -> assert_eq ~expected:[] (tracked path))
        [ "src/A.lagda"; "src/A.lagda.md"; "src/A.lagda.tex" ];
      let refuse prefix file =
        raises ~expected:prefix
          ~matches:(function
            | Failure message -> String.starts_with ~prefix message | _ -> false)
          (fun () -> ignore (tracked file))
      in
      refuse "source path too long" (path 1);
      List.iter
        (refuse "invalid tracked source entry")
        [ "src2/A.agda"; "src/../A.agda"; "src/\127.agda"; "src/\255.agda" ])
