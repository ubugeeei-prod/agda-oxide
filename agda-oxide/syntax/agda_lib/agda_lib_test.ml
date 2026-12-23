module AgdaLib = Agda_lib

let describe, equal_string, require = Test.(describe, equal_string, require)

let () =
  describe "agda_lib" @@ fun it ->
  let parse text =
    match AgdaLib.parse text with
    | Ok library -> library
    | Error error ->
        Test.fail (AgdaLib.error_message ~file:"test.agda-lib" error)
  in
  it "should resolve dependencies by name as Agda's findLib' does" (fun () ->
      let library text = parse text in
      let known =
        [
          ("/l/a/a.agda-lib", library "name: a-1\ndepend: c\n");
          ("/l/a2/a.agda-lib", library "name: a-02\n");
          ("/l/a3/a.agda-lib", library "name: a-2\n");
          ("/l/c/c.agda-lib", library "name: c\ndepend: a-1\n");
          ("/l/d/d.agda-lib", library "name: d\n");
          ("/l/d2/d.agda-lib", library "name: d\n");
        ]
      in
      let files text =
        match AgdaLib.dependencies ~known (library text) with
        | Ok (found, missing) ->
            String.concat " "
              (List.map fst found
              @ if missing = [] then [] else "missing" :: missing)
        | Error error -> AgdaLib.resolve_error_message error
      in
      (* An exact version, leading zeros aside. [a-1] needs [c], which
         needs [a-1] again: each library is resolved once. *)
      equal_string ~expected:"/l/a/a.agda-lib /l/c/c.agda-lib"
        (files "depend: a-01\n");
      (* [a] alone picks the highest version, where [a-02] and [a-2] tie. *)
      require
        (Test.contains (files "depend: a\n") "Ambiguous library 'a'")
        (files "depend: a\n");
      require
        (Test.contains (files "depend: d\n") "/l/d2/d.agda-lib")
        (files "depend: d\n");
      equal_string ~expected:"/l/c/c.agda-lib /l/a/a.agda-lib"
        (files "depend: c\n");
      (* An unknown name is skipped and reported, and the rest resolve. *)
      equal_string ~expected:"/l/c/c.agda-lib /l/a/a.agda-lib missing e f"
        (files "depend: e, c, f\n");
      equal_string ~expected:"" (files "name: z\n"))
