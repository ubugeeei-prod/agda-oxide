let describe, require = Test.(describe, require)

let () =
  describe "embedded editor assets" @@ fun it ->
  it "should identify the build's assets by a hexadecimal digest" (fun () ->
      require (String.length Editor_assets.digest = 32) Editor_assets.digest;
      String.iter
        (fun c ->
          require (String.contains "0123456789abcdef" c) Editor_assets.digest)
        Editor_assets.digest;
      require (Editor_assets.system <> "") "no build system");
  it "should hold each asset once, in path order, below an editor directory"
    (fun () ->
      let paths = List.map fst Editor_assets.files in
      require
        (List.sort_uniq String.compare paths = paths)
        "unsorted or repeated paths";
      List.iter
        (fun path ->
          require
            (List.exists
               (fun editor -> String.starts_with ~prefix:(editor ^ "/") path)
               [ "vscode"; "neovim"; "emacs"; "helix"; "zed" ])
            path;
          require
            (not (List.mem "node_modules" (String.split_on_char '/' path)))
            path)
        paths)
