let describe, assert_eq, equal_string = Test.(describe, assert_eq, equal_string)
let require, raises, invalid_argument = Test.(require, raises, invalid_argument)

(* Snap refuses symbolic links in a snapshot path, so resolve the temporary
   root before handing it to a case. *)
let within_directory run =
  Exec.with_directory (fun directory ->
      let root = Unix.realpath directory in
      run root (Filename.concat root "pending"))

let with_store directory run =
  let previous = Sys.getenv_opt "AGX_SNAP_DIR" |> Option.value ~default:"" in
  (* Tests set the variable before starting any workers and restore it after
     joining them. *)
  let putenv = Unix.putenv [@alert "-unsafe_multidomain"] in
  putenv "AGX_SNAP_DIR" directory;
  Fun.protect ~finally:(fun () -> putenv "AGX_SNAP_DIR" previous) run

let write path contents =
  Out_channel.with_open_bin path (fun channel -> output_string channel contents)

let read path = In_channel.with_open_bin path In_channel.input_all

let fails ~expected run =
  raises ~expected
    ~matches:(function
      | Failure message -> String.ends_with ~suffix:expected message
      | _ -> false)
    run

let stage ~directory ~file ~path contents =
  with_store directory (fun () ->
      fails ~expected:"proposal staged, review it before accepting" (fun () ->
          Snap.check ~file ~path contents))

let () =
  describe "agx-snap" @@ fun it ->
  it "should compare every byte while ordinary checks stay read-only" (fun () ->
      within_directory (fun root directory ->
          let path = "example.snap" in
          let file = Filename.concat root path in
          write file "one\r\ntwo\000\n";
          with_store "" (fun () ->
              Snap.check ~file ~path "one\r\ntwo\000\n";
              fails ~expected:"mismatch, set AGX_SNAP_DIR to stage it"
                (fun () -> Snap.check ~file ~path "one\r\ntwo\000");
              fails ~expected:"mismatch, set AGX_SNAP_DIR to stage it"
                (fun () ->
                  Snap.check
                    ~file:(Filename.concat root "absent.snap")
                    ~path:"absent.snap" ""));
          equal_string ~expected:"one\r\ntwo\000\n" (read file);
          require (not (Sys.file_exists directory)) "a store was created"));
  it "should stage binary data and accept it without rewriting other snapshots"
    (fun () ->
      within_directory (fun root directory ->
          let path = "example.snap" in
          let file = Filename.concat root path in
          write file "";
          stage ~directory ~file ~path "\000\255\r\n";
          stage ~directory
            ~file:(Filename.concat root "new.snap")
            ~path:"new.snap" "new\n";
          assert_eq ~expected:[ path; "new.snap" ] (Snap.pending ~directory);
          assert_eq
            ~expected:(Some { Snap.before = Some ""; after = "\000\255\r\n" })
            (Snap.read ~directory ~path);
          equal_string ~expected:"" (read file);
          Snap.accept ~directory ~root ~path;
          equal_string ~expected:"\000\255\r\n" (read file);
          assert_eq ~expected:[ "new.snap" ] (Snap.pending ~directory)));
  it "should create a nested baseline that was missing" (fun () ->
      within_directory (fun root directory ->
          let path = "fixtures/first.snap" in
          let file = Filename.concat root path in
          stage ~directory ~file ~path "";
          assert_eq
            ~expected:(Some { Snap.before = None; after = "" })
            (Snap.read ~directory ~path);
          Snap.accept ~directory ~root ~path;
          equal_string ~expected:"" (read file);
          assert_eq ~expected:[] (Snap.pending ~directory)));
  it "should refuse an edited or newly created baseline" (fun () ->
      within_directory (fun root directory ->
          List.iter
            (fun before ->
              let path = "example.snap" in
              let file = Filename.concat root path in
              Option.iter (write file) before;
              stage ~directory ~file ~path "proposed";
              write file "edited";
              fails ~expected:"baseline changed, stage a new proposal"
                (fun () -> Snap.accept ~directory ~root ~path);
              equal_string ~expected:"edited" (read file);
              assert_eq
                ~expected:(Some { Snap.before; after = "proposed" })
                (Snap.read ~directory ~path);
              Unix.unlink file)
            [ None; Some "old" ]));
  it "should discard the proposal without changing the baseline" (fun () ->
      within_directory (fun root directory ->
          let path = "example.snap" in
          let file = Filename.concat root path in
          write file "old";
          stage ~directory ~file ~path "new";
          Snap.discard ~directory ~path;
          Snap.discard ~directory ~path;
          equal_string ~expected:"old" (read file);
          assert_eq ~expected:None (Snap.read ~directory ~path)));
  it "should reject traversal, empty components, and non-snapshot paths"
    (fun () ->
      within_directory (fun root directory ->
          List.iter
            (fun path ->
              invalid_argument (fun () -> Snap.discard ~directory ~path);
              invalid_argument (fun () -> Snap.check ~file:root ~path "unused"))
            [
              "/absolute.snap";
              "a/../escape.snap";
              "a/./ambiguous.snap";
              "a//empty.snap";
              "a\\native.snap";
              "C:drive.snap";
              "anything.txt";
              "line\nbreak.snap";
            ]));
  it "should reject symlinked write locations and list no symlink proposals"
    (fun () ->
      within_directory (fun root directory ->
          Unix.mkdir directory 0o700;
          let real = Filename.concat root "real" in
          let linked = Filename.concat root "linked" in
          Unix.mkdir real 0o700;
          Unix.symlink ~to_dir:true real linked;
          let file = Filename.concat root "example.snap" in
          write file "old";
          with_store (linked ^ "/") (fun () ->
              fails ~expected:"expected a real directory" (fun () ->
                  Snap.check ~file ~path:"example.snap" "new"));
          stage ~directory ~file ~path:"example.snap" "new";
          Unix.symlink file (Filename.concat directory "other.snap.new");
          assert_eq ~expected:[ "example.snap" ] (Snap.pending ~directory);
          fails ~expected:"expected a real directory" (fun () ->
              Snap.accept ~directory ~root:linked ~path:"example.snap");
          Unix.unlink file;
          let outside = Filename.concat real "outside.snap" in
          write outside "old";
          Unix.symlink outside file;
          fails ~expected:"expected a regular file" (fun () ->
              Snap.accept ~directory ~root ~path:"example.snap");
          equal_string ~expected:"old" (read outside)));
  it "should bound snapshots and reject invalid proposal records" (fun () ->
      within_directory (fun root directory ->
          let path = "example.snap" in
          let file = Filename.concat root path in
          let limit = 1024 * 1024 in
          let at_limit = String.make limit 'x' in
          write file at_limit;
          Snap.check ~file ~path at_limit;
          let oversized = at_limit ^ "x" in
          fails ~expected:"snapshot exceeds 1 MiB" (fun () ->
              Snap.check ~file ~path oversized);
          write file oversized;
          fails ~expected:"snapshot exceeds 1 MiB" (fun () ->
              Snap.check ~file ~path at_limit);
          Unix.mkdir directory 0o700;
          let record = Filename.concat directory (path ^ ".new") in
          List.iter
            (fun contents ->
              write record contents;
              fails ~expected:"invalid proposal record" (fun () ->
                  ignore (Snap.read ~directory ~path)))
            [
              "truncated";
              "NOT-SNAP\000\000\000\000\000\000\000\000\000";
              "AGX-SNAP\001\003\000\000\000\000\000\000\000\000";
              "AGX-SNAP\001\000\000\000\000\000\255\255\255\255";
              "AGX-SNAP\001\000\000\000\000\000\000\000\000\000extra";
              (* A full header with another magic. *)
              "NOT-SNAP\001\000\000\000\000\000\000\000\000\000";
              (* A baseline payload although none is present. *)
              "AGX-SNAP\001\000\001\000\000\000\000\000\000\000x";
            ]));
  it "should bound traversal of the proposal store" (fun () ->
      within_directory (fun _ directory ->
          Unix.mkdir directory 0o700;
          let parent = ref directory in
          for _ = 1 to 64 do
            parent := Filename.concat !parent "nested";
            Unix.mkdir !parent 0o700
          done;
          fails ~expected:"proposal directory is too deep" (fun () ->
              ignore (Snap.pending ~directory))));
  it "should stage different IDs in the same directory concurrently" (fun () ->
      within_directory (fun root directory ->
          let run path =
            let file = Filename.concat root path in
            fails ~expected:"proposal staged, review it before accepting"
              (fun () -> Snap.check ~file ~path path)
          in
          with_store directory (fun () ->
              let spawn =
                Domain.spawn [@alert "-do_not_spawn_domains-unsafe_multidomain"]
              in
              let first = spawn (fun () -> run "nested/first.snap") in
              Fun.protect
                ~finally:(fun () -> Domain.join first)
                (fun () -> run "nested/second.snap"));
          assert_eq
            ~expected:[ "nested/first.snap"; "nested/second.snap" ]
            (Snap.pending ~directory)));
  it "should ignore malformed proposal names and missing nested proposals"
    (fun () ->
      within_directory (fun root directory ->
          Unix.mkdir directory 0o700;
          Unix.mkdir (Filename.concat directory "invalid ") 0o700;
          write (Filename.concat directory "invalid:leaf.snap.new") "ignored";
          assert_eq ~expected:[] (Snap.pending ~directory);
          let path = "missing/example.snap" in
          assert_eq ~expected:None (Snap.read ~directory ~path);
          Snap.discard ~directory ~path;
          fails ~expected:"no pending proposal" (fun () ->
              Snap.accept ~directory ~root ~path);
          let path = "example.snap" in
          stage ~directory ~file:(Filename.concat root path) ~path "new";
          fails ~expected:"snapshot root is missing" (fun () ->
              Snap.accept ~directory ~root:(Filename.concat root "absent") ~path);
          assert_eq ~expected:[ path ] (Snap.pending ~directory)));
  it "should list only staged records and accept through a current directory"
    (fun () ->
      within_directory (fun root directory ->
          let path = "example.snap" in
          stage ~directory ~file:(Filename.concat root path) ~path "new";
          write (Filename.concat directory "notes.txt") "ignored";
          (* A trailing [.] names the directory itself. *)
          let current = Filename.concat directory "." in
          assert_eq ~expected:[ path ] (Snap.pending ~directory:current);
          Snap.accept ~directory:current ~root ~path;
          equal_string ~expected:"new" (read (Filename.concat root path));
          assert_eq ~expected:[] (Snap.pending ~directory)));
  it "should refuse a proposal whose baseline directory has gone" (fun () ->
      within_directory (fun root directory ->
          let path = "nested/example.snap" in
          let nested = Filename.concat root "nested" in
          Unix.mkdir nested 0o700;
          let file = Filename.concat root path in
          write file "old";
          stage ~directory ~file ~path "new";
          Sys.remove file;
          Unix.rmdir nested;
          fails ~expected:"baseline changed, stage a new proposal" (fun () ->
              Snap.accept ~directory ~root ~path);
          assert_eq ~expected:[ path ] (Snap.pending ~directory)));
  it "should refuse excessive or noncanonical proposal paths" (fun () ->
      within_directory (fun root directory ->
          List.iter
            (fun path ->
              invalid_argument (fun () -> ignore (Snap.read ~directory ~path)))
            [
              "trailing /leaf.snap";
              String.make 241 'x' ^ "/leaf.snap";
              String.concat "/" (List.init 65 (fun _ -> "x")) ^ "/leaf.snap";
              String.make 4096 'x' ^ ".snap";
            ];
          List.iter
            (fun path ->
              invalid_argument (fun () -> ignore (Snap.pending ~directory:path)))
            [ ""; String.make 4097 'x' ];
          fails ~expected:"directory path is too deep" (fun () ->
              ignore
                (Snap.pending
                   ~directory:(String.concat "/" (List.init 70 (fun _ -> "x")))));
          fails ~expected:"directory path contains .." (fun () ->
              ignore (Snap.pending ~directory:(Filename.concat root "..")))));
  it "should find the proposal store in AGX_SNAP_DIR or below the root"
    (fun () ->
      with_store "" (fun () ->
          equal_string ~expected:"/work/.tools/snap" (Snap.store ~root:"/work"));
      with_store "custom" (fun () ->
          equal_string ~expected:"/work/custom" (Snap.store ~root:"/work"));
      with_store "/elsewhere/snap" (fun () ->
          equal_string ~expected:"/elsewhere/snap" (Snap.store ~root:"/work")))
