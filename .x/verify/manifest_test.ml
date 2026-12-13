let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "manifest" @@ fun it ->
  let revision = String.make 40 'a' in
  let entry ?(name = "example") ?(path = ".x/fixtures/git/example")
      ?(roots = {|["src"]|}) ?(notices = {|{"LICENSE":"digest"}|}) ?(extra = "")
      () =
    Printf.sprintf
      {|{"name":"%s","path":"%s","release":"v1","revision":"%s","oracle_version":"2.8.0","notices":%s,"entrypoints":["src/Main.agda"],"include":["%s/src"],"flags":["--safe"],"coverage_roots":%s%s}|}
      name path revision notices path roots extra
  in
  let manifest entries =
    Printf.sprintf {|{"schema":1,"fixtures":[%s]}|} (String.concat "," entries)
  in
  it "should parse every field of a fixture" (fun () ->
      assert_eq
        ~expected:
          (Ok
             [
               {
                 Manifest.name = "example";
                 path = ".x/fixtures/git/example";
                 release = "v1";
                 revision;
                 oracle_version = "2.8.0";
                 notices = [ ("LICENSE", "digest") ];
                 entrypoints = [ "src/Main.agda" ];
                 includes = [ ".x/fixtures/git/example/src" ];
                 flags = [ "--safe" ];
                 coverage_roots = [ "src" ];
                 coverage_extensions = [ ".agda" ];
                 coverage_includes = [ ".x/fixtures/git/example/src" ];
               };
             ])
        (Manifest.parse (manifest [ entry () ])));
  it "should allow an explicit whole checkout and literate sources" (fun () ->
      let extra =
        {|,"coverage_extensions":[".lagda",".lagda.md",".lagda.tex"]|}
      in
      match Manifest.parse (manifest [ entry ~roots:{|["."]|} ~extra () ]) with
      | Ok [ fixture ] ->
          assert_eq ~expected:[ "." ] fixture.coverage_roots;
          assert_eq
            ~expected:[ ".lagda"; ".lagda.md"; ".lagda.tex" ]
            fixture.coverage_extensions
      | _ -> Test.fail "expected a literate fixture");
  it "should prefer coverage_include over include for the corpus" (fun () ->
      let extra = {|,"coverage_include":["lib"]|} in
      match Manifest.parse (manifest [ entry ~extra () ]) with
      | Ok [ fixture ] ->
          assert_eq ~expected:[ "lib" ] fixture.coverage_includes;
          assert_eq ~expected:[ ".x/fixtures/git/example/src" ] fixture.includes
      | _ -> Test.fail "expected one fixture");
  it "should name the first invalid field" (fun () ->
      let rejects expected document =
        assert_eq
          ~expected:(Error ("invalid fixture manifest field: " ^ expected))
          (Manifest.parse document)
      in
      rejects "schema" {|{"schema":2,"fixtures":[]}|};
      rejects "fixtures" {|{"schema":1,"fixtures":[]}|};
      rejects "name" (manifest [ entry ~name:"results" () ]);
      rejects "name" (manifest [ entry ~name:"Example" () ]);
      rejects "path" (manifest [ entry ~path:".x/fixtures/other/example" () ]);
      rejects "path" (manifest [ entry ~path:".x/fixtures/git/../x" () ]);
      rejects "coverage_roots" (manifest [ entry ~roots:"[]" () ]);
      rejects "coverage_roots" (manifest [ entry ~roots:{|["/src"]|} () ]);
      rejects "coverage_roots" (manifest [ entry ~roots:{|[".","src"]|} () ]);
      rejects "coverage_roots" (manifest [ entry ~roots:{|["./src"]|} () ]);
      List.iter
        (fun values ->
          let extra = {|,"coverage_extensions":|} ^ values in
          rejects "coverage_extensions" (manifest [ entry ~extra () ]))
        [
          "[]";
          "null";
          {|[".agda",".agda"]|};
          {|[".md"]|};
          {|[".lagda.*"]|};
          {|[".lagda",0]|};
        ];
      rejects "notices" (manifest [ entry ~notices:"{}" () ]);
      rejects "LICENSE" (manifest [ entry ~notices:{|{"LICENSE":1}|} () ]));
  it "should refuse a duplicate name or path" (fun () ->
      let other = entry ~path:".x/fixtures/git/other" () in
      assert_eq
        ~expected:(Error "invalid fixture manifest field: duplicate name")
        (Manifest.parse (manifest [ entry (); other ]));
      let other = entry ~name:"other" () in
      assert_eq
        ~expected:(Error "invalid fixture manifest field: duplicate path")
        (Manifest.parse (manifest [ entry (); other ])));
  it "should locate malformed JSON in the manifest" (fun () ->
      assert_eq
        ~expected:
          (Error ".x/fixtures/manifest.json at byte 0: expected JSON value")
        (Manifest.parse "?"));
  it "should accept only owned relative paths and object ids" (fun () ->
      assert_eq ~expected:true (Manifest.relative_path "src/Data/Nat.agda");
      List.iter
        (fun path -> assert_eq ~expected:false (Manifest.relative_path path))
        [ ""; "/src"; "src/"; "./src"; "src/../x"; ".git/x"; "a\\b"; "a\nb" ];
      assert_eq ~expected:true (Manifest.object_id (String.make 64 '0'));
      List.iter
        (fun id -> assert_eq ~expected:false (Manifest.object_id id))
        [ String.make 39 'a'; String.make 40 'A'; String.make 40 'g' ])
