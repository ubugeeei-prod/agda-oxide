let describe, require = Test.(describe, require)
let read_file path = In_channel.with_open_bin path In_channel.input_all
let features = "../../../.x/fixtures/owned/features"
let max_steps = 10_000_000

let show (diagnostic : Check.diagnostic) =
  Printf.sprintf "%d+%d %d:%d %s" diagnostic.start diagnostic.length
    diagnostic.line diagnostic.column diagnostic.message

(* Everything an editor shows of a check: its result with the warnings and
   remaining steps, the errors that recovery found, and the occurrences and
   highlights of navigation. *)
let summary (outcome : Recovery.outcome) =
  let occurrence (found : Navigation.occurrence) =
    let symbol = found.symbol in
    Printf.sprintf "%d+%d %s %s %s %s %s" found.start found.length
      symbol.qualified
      (Navigation.kind_name symbol.kind)
      (Option.value symbol.type_ ~default:"-")
      (String.concat "," symbol.builtins)
      (match symbol.site with
      | Some site -> Printf.sprintf "%s:%d" site.path site.site_start
      | None -> "-")
  in
  let result =
    match outcome.result with
    | Ok checked ->
        Printf.sprintf "ok %d: %s"
          (Check.remaining_steps checked)
          (String.concat "; " (List.map show (Check.warnings checked)))
    | Error error -> "error " ^ show error
  in
  String.concat "\n"
    ((result :: List.map show outcome.errors)
    @ List.map occurrence
        (Navigation.occurrences (Check.navigation_index outcome.navigation))
    @ [
        string_of_int
          (List.length (Check.navigation_highlights outcome.navigation));
      ])

(* An editor check with error recovery, as the language server runs it. *)
let check ?interrupt cache ~load ~path text =
  match Result.bind (Check.scan ~path (Source.of_string text)) Check.parse with
  | Error error -> "parse " ^ show error
  | Ok syntax ->
      summary
        (Recovery.check ~max_steps ~path
           ~run:(fun ?max_steps:limit ~navigate syntax ->
             Check.from_syntax_editor ?interrupt cache
               ~further:(Option.is_some limit)
               ~max_steps:(Option.value limit ~default:max_steps)
               ~navigate ~path ~load
               ~speculate:(fun () -> (load, fun () -> load))
               syntax)
           syntax)

let cold () =
  Check.editor_imports
    ~limits:
      { Check.default_editor_limits with max_prefixes = 0; max_checkpoints = 0 }
    ()

let starts text =
  let lines = ref [ 0 ] in
  String.iteri
    (fun index byte ->
      if byte = '\n' && index + 1 < String.length text then
        lines := (index + 1) :: !lines)
    text;
  Array.of_list (List.rev !lines)

(* An edit at a random line: a blank line, a comment, a stray character,
   a deleted byte, a space, a new declaration at the end, or the original
   text back. *)
let edit random original text step =
  let lines = starts text in
  let line = lines.(Random.State.int random (Array.length lines)) in
  let length = String.length text in
  let at offset = min length (line + offset) in
  let insert offset inserted =
    let offset = at offset in
    String.sub text 0 offset ^ inserted
    ^ String.sub text offset (length - offset)
  in
  match Random.State.int random 8 with
  | 0 -> insert 0 "\n"
  | 1 -> insert 0 "-- note\n"
  | 2 -> insert (Random.State.int random 16) "x"
  | 3 ->
      let offset = min (length - 1) (at (Random.State.int random 16)) in
      String.sub text 0 offset
      ^ String.sub text (offset + 1) (length - offset - 1)
  | 4 -> insert (Random.State.int random 16) " "
  | 5 -> Printf.sprintf "%s\nag2o%d : Set\nag2o%d = Set\n" text step step
  | _ -> original

(* Check every text of a random edit sequence with the shared cache and
   with a cache that keeps nothing, and compare what each shows. *)
let differential ~cache ~load ~path ~random ~edits original =
  let text = ref original in
  for step = 0 to edits do
    if step > 0 then text := edit random original !text step;
    let warm = check cache ~load ~path !text in
    let fresh = check (cold ()) ~load ~path !text in
    if warm <> fresh then
      Test.failf "%s after %d edits:\n%s\nresumed:\n%s\nfrom the start:\n%s"
        path step !text warm fresh
  done

let modules = Hashtbl.create 8

let load name =
  match Hashtbl.find_opt modules name with
  | Some text ->
      Check.Loaded (name ^ ".agda", Source.of_string text, Check.No_library)
  | None -> Check.Missing

let project () =
  Hashtbl.reset modules;
  Hashtbl.replace modules "Base"
    "module Base where\n\
     data Nat : Set where\n\
    \  zero : Nat\n\
    \  suc : Nat → Nat\n\
     _+_ : Nat → Nat → Nat\n\
     zero + n = n\n\
     suc m + n = suc (m + n)\n\
     postulate old : Nat\n\
     {-# WARNING_ON_USAGE old \"Use zero.\" #-}\n"

let root =
  "module Root where\n\
   open import Base\n\
   one : Nat\n\
   one = suc zero\n\
   two : Nat\n\
   two = one + one\n\
   three : Nat\n\
   three = two + one\n\
   four : Nat\n\
   four = three + one\n"

let statistics = Check.editor_statistics

let () =
  describe "check checkpoints" @@ fun it ->
  it "should resume an edit after the first change from a checkpoint" (fun () ->
      project ();
      let cache = Check.editor_imports () in
      let path = "Root.agda" in
      ignore (check cache ~load ~path root);
      let edited = root ^ "five : Nat\nfive = four + one\n" in
      ignore (check cache ~load ~path edited);
      require ((statistics cache).checkpoints_taken > 0) "took no checkpoint";
      let resumed = (statistics cache).resumed in
      Test.assert_eq
        ~expected:(check (cold ()) ~load ~path (edited ^ "\n"))
        (check cache ~load ~path (edited ^ "\n"));
      require ((statistics cache).resumed > resumed) "did not resume");
  it "should check again from the start when an import changes" (fun () ->
      project ();
      let cache = Check.editor_imports () in
      let path = "Root.agda" in
      ignore (check cache ~load ~path root);
      ignore (check cache ~load ~path (root ^ "\n"));
      Hashtbl.replace modules "Base"
        "module Base where\ndata Nat : Set where\n  zero : Nat\n";
      let resumed = (statistics cache).resumed in
      let text = root ^ "\n\n" in
      Test.assert_eq
        ~expected:(check (cold ()) ~load ~path text)
        (check cache ~load ~path text);
      Test.equal_int ~expected:resumed (statistics cache).resumed;
      Test.equal_int ~expected:0 (statistics cache).checkpoints);
  it "should stop at a boundary when interrupted and keep no result" (fun () ->
      project ();
      let cache = Check.editor_imports () in
      let path = "Root.agda" in
      ignore (check cache ~load ~path root);
      let boundaries = ref 0 in
      let interrupt () =
        incr boundaries;
        !boundaries > 2
      in
      let edited = root ^ "five : Nat\nfive = four + one\n" in
      Test.raises ~expected:"Check.Cancelled"
        ~matches:(function Check.Cancelled -> true | _ -> false)
        (fun () -> ignore (check ~interrupt cache ~load ~path edited));
      require (!boundaries = 3) "checked past the interrupted boundary";
      Test.assert_eq
        ~expected:(check (cold ()) ~load ~path edited)
        (check cache ~load ~path edited));
  it "should keep no more checkpoints than its limits" (fun () ->
      project ();
      let cache =
        Check.editor_imports
          ~limits:{ Check.default_editor_limits with max_checkpoints = 1 }
          ()
      in
      let path = "Root.agda" in
      let text = ref root in
      for step = 1 to 6 do
        text := !text ^ Printf.sprintf "n%d : Nat\nn%d = one\n" step step;
        ignore (check cache ~load ~path !text);
        require ((statistics cache).checkpoints <= 1) "kept too many"
      done;
      let small =
        Check.editor_imports
          ~limits:
            { Check.default_editor_limits with max_checkpoint_entries = 1 }
          ()
      in
      ignore (check small ~load ~path root);
      ignore (check small ~load ~path (root ^ "\n"));
      Test.equal_int ~expected:0 (statistics small).checkpoints);
  it "should show after every random edit what a check from the start shows"
    (fun () ->
      project ();
      let random = Random.State.make [| 2306 |] in
      differential ~cache:(Check.editor_imports ()) ~load ~path:"Root.agda"
        ~random ~edits:24 root;
      let directories =
        Sys.readdir features |> Array.to_list |> List.sort String.compare
        |> List.filter (fun entry ->
               Sys.is_directory (Filename.concat features entry))
      in
      let cache = Check.editor_imports () in
      List.iter
        (fun directory ->
          Sys.readdir (Filename.concat features directory)
          |> Array.to_list |> List.sort String.compare
          |> List.filter (fun name -> Filename.check_suffix name ".agda")
          |> List.iter (fun name ->
                 let path = Filename.concat directory name in
                 differential ~cache
                   ~load:(fun _ -> Check.Missing)
                   ~path ~random ~edits:3
                   (read_file (Filename.concat features path))))
        directories)
