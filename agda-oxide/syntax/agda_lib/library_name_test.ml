module AgdaLib = Agda_lib

let describe, equal_string = Test.(describe, equal_string)

(* The file that [depend] chooses among libraries with the given names. A file
   is called as its library. *)
let chosen depend names =
  let library name depends =
    { AgdaLib.name; depends; includes = []; flags = []; unknown_fields = [] }
  in
  let known = List.map (fun name -> (name, library (Some name) [])) names in
  match AgdaLib.dependencies ~known (library None [ depend ]) with
  | Ok ([ (file, _) ], []) -> file
  | Ok ([], [ missing ]) -> "missing " ^ missing
  | Ok _ -> Test.fail "one dependency has one library"
  | Error error -> AgdaLib.resolve_error_message error

let () =
  describe "library name" @@ fun it ->
  it "should compare the parts of versions as numbers" (fun () ->
      equal_string ~expected:"a-1.10" (chosen "a" [ "a-1.9"; "a-1.10"; "a-1" ]);
      equal_string ~expected:"a-1.9" (chosen "a-1.09" [ "a-1.9"; "a-1.10" ]));
  it "should prefer a library without a version" (fun () ->
      equal_string ~expected:"a" (chosen "a" [ "a-3"; "a"; "a-4" ]));
  it "should only read digits after the last dash as a version" (fun () ->
      equal_string ~expected:"missing a" (chosen "a" [ "a-b"; "a-1..2"; "-1" ]);
      equal_string ~expected:"a-b-2" (chosen "a-b" [ "a-1"; "a-b-2" ]))
