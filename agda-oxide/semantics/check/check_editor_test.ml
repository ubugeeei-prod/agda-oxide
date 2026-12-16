let describe, require, equal_int = Test.(describe, require, equal_int)

let suite_1 () =
  describe "check editor imports" @@ fun it ->
  let modules = Hashtbl.create 8 in
  let define ?(library = Check.No_library) name text =
    Hashtbl.replace modules name (Source.of_string text, library)
  in
  let reset () =
    Hashtbl.reset modules;
    define "C" "module C where\ndata T : Set where\n  t : T\n";
    define "A" "module A where\nopen import C public\nid : T → T\nid x = x\n";
    define "B" "module B where\npostulate P : Set\n"
  in
  let load name =
    match Hashtbl.find_opt modules name with
    | Some (source, library) -> Check.Loaded (name ^ ".agda", source, library)
    | None -> Check.Missing
  in
  let rewinds = ref 0 in
  let speculate () =
    ( load,
      fun () ->
        incr rewinds;
        load )
  in
  let root ?(name = "Root") ?(options = "{-# OPTIONS --no-sized-types #-}\n")
      ?(imports = [ "A"; "B" ]) body =
    options ^ "module " ^ name ^ " where\n"
    ^ String.concat ""
        (List.map (fun name -> "open import " ^ name ^ "\n") imports)
    ^ body
  in
  let summarize = function
    | Ok checked ->
        Ok
          ( Check.declarations checked,
            Check.remaining_steps checked,
            List.map
              (fun (warning : Check.diagnostic) -> warning.message)
              (Check.warnings checked) )
    | Error (error : Check.diagnostic) ->
        Error (error.kind, error.file, error.start, error.message)
  in
  let compare ?library ?(max_steps = 100_000) ?(name = "Root") cache text =
    let syntax =
      Source.of_string text |> Check.scan |> Result.get_ok |> Check.parse
      |> Result.get_ok
    in
    let path = name ^ ".agda" in
    let cold =
      Check.from_syntax ?library ~max_steps ~navigate:ignore ~path ~load syntax
    in
    let warm =
      Check.from_syntax_editor ?library cache ~max_steps ~path ~load ~speculate
        syntax
    in
    let show = function
      | Ok (declarations, steps, warnings) ->
          Printf.sprintf "checked %d with %d steps left, warnings: %s"
            declarations steps
            (String.concat "; " warnings)
      | Error (_, _, start, message) ->
          Printf.sprintf "error at %d: %s" start message
    in
    Test.assert_eq ~show ~expected:(summarize cold) (summarize warm);
    summarize warm
  in
  let statistics = Check.editor_statistics in
  let use = "x : T\nx = id t\n" in
  it "should reuse a prefix only while its options and inputs match" (fun () ->
      reset ();
      rewinds := 0;
      let cache = Check.editor_imports () in
      require (Result.is_ok (compare cache (root use))) "the root failed";
      equal_int ~expected:1 (statistics cache).captures;
      equal_int ~expected:0 (statistics cache).hits;
      ignore (compare cache (root (use ^ "y : T\ny = x\n")));
      ignore (compare cache (root "x : T\nx = P\n"));
      equal_int ~expected:2 (statistics cache).hits;
      (* Comments and layout among the imports keep the prefix. *)
      ignore (compare cache ("-- Notes.\n" ^ root use ^ "\n"));
      ignore
        (compare cache
           ("{-# OPTIONS --no-sized-types #-}\n\
             module Root where\n\
             open import A -- first\n\n\
             open   import B\n" ^ use));
      equal_int ~expected:4 (statistics cache).hits;
      equal_int ~expected:1 (statistics cache).captures;
      (* A transitive input changes its bytes, then its library flags. *)
      define "C" "module C where\ndata T : Set where\n  t u : T\n";
      ignore (compare cache (root use));
      equal_int ~expected:1 (statistics cache).invalidations;
      equal_int ~expected:1 !rewinds;
      define
        ~library:(Check.Library { file = "c.agda-lib"; flags = [ "--safe" ] })
        "C" "module C where\ndata T : Set where\n  t u : T\n";
      ignore (compare cache (root use));
      equal_int ~expected:2 (statistics cache).invalidations;
      equal_int ~expected:3 (statistics cache).captures;
      (* The root's options and library select another prefix. *)
      ignore (compare cache (root ~options:"" use));
      ignore
        (compare
           ~library:(Check.Library { file = "r.agda-lib"; flags = [] })
           cache (root use));
      equal_int ~expected:5 (statistics cache).captures;
      equal_int ~expected:3 (statistics cache).prefixes;
      let hits = (statistics cache).hits in
      ignore (compare cache (root ~options:"" use));
      equal_int ~expected:(hits + 1) (statistics cache).hits;
      (* Each module has a budget of its own. Every import fits in eight
         steps, so the prefix is restored and the root runs out alone. *)
      require
        (Result.is_error (compare ~max_steps:8 cache (root use)))
        "a restored prefix escaped the root's step budget";
      equal_int ~expected:(hits + 2) (statistics cache).hits;
      (* A budget below an import's recorded steps and a root that its
         imports reach are checked from scratch. *)
      require
        (Result.is_error (compare ~max_steps:0 cache (root use)))
        "a restored prefix escaped an import's step budget";
      ignore
        (compare ~name:"C" cache (root ~name:"C" ~imports:[ "A"; "B" ] use));
      equal_int ~expected:(hits + 2) (statistics cache).hits;
      equal_int ~expected:2 (statistics cache).invalidations);
  it "should take the steps of a check of every import after a restoration"
    (fun () ->
      reset ();
      let cache = Check.editor_imports () in
      (* Marking the root's constructor tests it against every range of
         imported ids, which a restored check sees as one and a check of
         every import as one per import. *)
      let inline =
        root
          "record Pair (A B : Set) : Set where\n\
          \  constructor _,_\n\
          \  field\n\
          \    fst : A\n\
          \    snd : B\n\
           {-# INLINE _,_ #-}\n"
      in
      require (Result.is_ok (compare cache inline)) "the root failed";
      ignore (compare cache ("-- A comment.\n" ^ inline));
      equal_int ~expected:1 (statistics cache).hits);
  it "should keep no prefix whose imports fail or run out of steps" (fun () ->
      reset ();
      let cache = Check.editor_imports () in
      define "B" "module B where\npostulate P : Set\nbad : P\nbad = Set\n";
      require
        (Result.is_error (compare cache (root use)))
        "a failing import was accepted";
      define "B" "module B where\npostulate P : Set\n";
      require
        (Result.is_error (compare ~max_steps:0 cache (root use)))
        "an exhausted import was accepted";
      equal_int ~expected:0 (statistics cache).captures;
      equal_int ~expected:0 (statistics cache).prefixes;
      (* A root that fails after its imports keeps the completed prefix. *)
      ignore (compare cache (root "x : T\nx = P\n"));
      ignore (compare cache (root use));
      equal_int ~expected:1 (statistics cache).captures;
      equal_int ~expected:1 (statistics cache).hits);
  it "should restore a private copy of the imports for every check" (fun () ->
      reset ();
      let cache = Check.editor_imports () in
      (* Each root binds NATURAL to its own type. A binding left behind in
         the restored state would refuse the next one. *)
      let own name =
        root
          ("data " ^ name ^ " : Set where\n  zero : " ^ name ^ "\n  suc : "
         ^ name ^ " → " ^ name ^ "\n{-# BUILTIN NATURAL " ^ name
         ^ " #-}\nthree : " ^ name ^ "\nthree = 3\n")
      in
      List.iter
        (fun name -> require (Result.is_ok (compare cache (own name))) name)
        [ "M"; "N"; "M" ];
      (* The last check continues from a checkpoint before the datatype. *)
      equal_int ~expected:2
        ((statistics cache).hits + (statistics cache).resumed);
      let retained = (statistics cache).retained_entries in
      ignore (compare cache (root use));
      equal_int ~expected:retained (statistics cache).retained_entries);
  it "should evict the least recently used prefix within its limits" (fun () ->
      reset ();
      let limits = { Check.default_editor_limits with max_prefixes = 2 } in
      let cache = Check.editor_imports ~limits () in
      let check imports = ignore (compare cache (root ~imports "")) in
      let expect ~hits ~captures ~evictions =
        equal_int ~expected:hits (statistics cache).hits;
        equal_int ~expected:captures (statistics cache).captures;
        equal_int ~expected:evictions (statistics cache).evictions
      in
      check [ "A" ];
      check [ "B" ];
      check [ "A" ];
      expect ~hits:1 ~captures:2 ~evictions:0;
      (* [B] is the least recently used. *)
      check [ "A"; "B" ];
      expect ~hits:1 ~captures:3 ~evictions:1;
      check [ "A" ];
      check [ "B" ];
      expect ~hits:2 ~captures:4 ~evictions:2;
      check [ "A" ];
      expect ~hits:3 ~captures:4 ~evictions:2;
      equal_int ~expected:2 (statistics cache).prefixes;
      (* A prefix larger than every limit together is not kept. *)
      let small =
        Check.editor_imports
          ~limits:{ Check.default_editor_limits with max_bytes = 16 }
          ()
      in
      ignore (compare small (root use));
      ignore (compare small (root use));
      equal_int ~expected:0 (statistics small).prefixes;
      equal_int ~expected:2 (statistics small).refusals;
      equal_int ~expected:0 (statistics small).hits)

let run () = suite_1 ()
