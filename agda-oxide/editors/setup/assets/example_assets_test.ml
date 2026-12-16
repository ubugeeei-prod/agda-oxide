let describe, require = Test.(describe, require)

let () =
  describe "embedded example assets" @@ fun it ->
  it "should hold each example module once, in path order" (fun () ->
      let paths = List.map fst Example_assets.files in
      require
        (List.sort_uniq String.compare paths = paths)
        "unsorted or repeated paths";
      require
        (List.mem "examples/holes_and_give.agda" paths)
        "the first example is missing";
      List.iter
        (fun path ->
          require
            (String.starts_with ~prefix:"examples/" path
            && (Filename.check_suffix path ".agda"
               || path = "examples/examples.json"))
            path)
        paths);
  it "should name each module after its file" (fun () ->
      List.iter
        (fun (path, contents) ->
          if Filename.check_suffix path ".agda" then
            let name = Filename.chop_extension (Filename.basename path) in
            require
              (Test.contains contents ("\nmodule " ^ name ^ " where\n"))
              path)
        Example_assets.files);
  it "should identify the examples by a hexadecimal digest" (fun () ->
      require (String.length Example_assets.digest = 32) Example_assets.digest)
