let describe, require, raises = Test.(describe, require, raises)
let equal_string, invalid_argument = Test.(equal_string, invalid_argument)
let assert_eq = Test.assert_eq

let run () =
  describe "cranelift" @@ fun it ->
  let run_object, equal_word, check_linked_words, not_equal =
    Cranelift_support_test.
      (run_object, equal_word, check_linked_words, not_equal)
  in

  let constant number =
    let module_ = Cranelift.create () in
    let entry = Cranelift.declare module_ ~parameters:0 in
    let block, _ = Cranelift.block entry ~parameters:0 in
    Cranelift.return block (Cranelift.iconst block number);
    (module_, entry)
  in

  let errors action =
    raises ~expected:"Cranelift.Error"
      ~matches:(function Cranelift.Error _ -> true | _ -> false)
      action
  in
  it "should retain independent unary entry mappings across collection"
    (fun () ->
      let plus n =
        let owner = Cranelift.create () in
        let entry = Cranelift.declare owner ~parameters:1 in
        let block, params = Cranelift.block entry ~parameters:1 in
        Cranelift.return block
          (Cranelift.binary block Cranelift.Add params.(0)
             (Cranelift.iconst block n));
        Cranelift.unary owner ~entry
      in
      match (plus 1, plus 2) with
      | Some a, Some b ->
          Gc.full_major ();
          require (Cranelift.code_size a > 0) "empty native unary entry";
          assert_eq ~expected:42 (Cranelift.invoke_unary a 41);
          assert_eq ~expected:43 (Cranelift.invoke_unary b 41)
      | _ -> ());
  it "should reject non-unary signatures before materializing code" (fun () ->
      let owner, entry = constant 0 in
      errors (fun () -> ignore (Cranelift.unary owner ~entry)));
  let countdown limit decrement =
    let owner = Cranelift.create () in
    let entry = Cranelift.declare owner ~parameters:1 in
    let start, input = Cranelift.block entry ~parameters:1 in
    let header, state = Cranelift.block entry ~parameters:3 in
    let body, _ = Cranelift.block entry ~parameters:0 in
    let exit, _ = Cranelift.block entry ~parameters:0 in
    Cranelift.jump start header
      [| Cranelift.iconst start limit; input.(0); Cranelift.iconst start 0 |];
    let fuel, remaining, count = (state.(0), state.(1), state.(2)) in
    let zero = Cranelift.iconst header 0 in
    let keep = Cranelift.compare header Cranelift.Not_equal remaining zero in
    let live = Cranelift.compare header Cranelift.Not_equal fuel zero in
    let test = Cranelift.binary header Cranelift.And keep live in
    Cranelift.branch header test ~yes:body ~no:exit;
    let one = Cranelift.iconst body 1 in
    let next = Cranelift.binary body decrement fuel one in
    let rest = Cranelift.binary body Cranelift.Sub remaining one in
    let total = Cranelift.binary body Cranelift.Add count one in
    Cranelift.jump body header [| next; rest; total |];
    Cranelift.return exit count;
    (owner, entry)
  in
  it "should leave a unary loop on either the state test or the fuel limit"
    (fun () ->
      List.iter
        (fun limit ->
          let owner, entry = countdown limit Cranelift.Sub in
          require
            (Test.contains (Cranelift.unary_dump owner ~entry) "brif")
            "missing loop test";
          require
            (String.length (Cranelift.unary_object owner ~entry) > 64)
            "empty unary object";
          match Cranelift.unary owner ~entry with
          | None -> ()
          | Some code ->
              Gc.full_major ();
              List.iter
                (fun n ->
                  assert_eq
                    ~expected:(if n < 0 then limit else min n limit)
                    (Cranelift.invoke_unary code n))
                [ 0; 1; 37; limit; limit + 1; max_int; -1; 0 ])
        [ 1; 4096 ]);
  it "should refuse out-of-range fuel and a nondecreasing loop" (fun () ->
      List.iter
        (fun (fuel, op) ->
          let owner, entry = countdown fuel op in
          errors (fun () -> ignore (Cranelift.unary_dump owner ~entry));
          errors (fun () -> ignore (Cranelift.unary_object owner ~entry));
          match Cranelift.unary owner ~entry with
          | None -> ()
          | Some _ -> Test.fail "published an unbounded unary loop"
          | exception Cranelift.Error _ -> ())
        [ (0, Cranelift.Sub); (4097, Cranelift.Sub); (7, Cranelift.Add) ]);
  it "should execute constants as native code" (fun () ->
      List.iter
        (fun number ->
          let module_, entry = constant number in
          equal_word ~expected:number (run_object module_ ~entry))
        [ 0; 42; -1; min_int; max_int ]);
  it "should pass runtime arguments to declared functions" (fun () ->
      let module_ = Cranelift.create () in
      let add = Cranelift.declare module_ ~parameters:2 in
      let entry = Cranelift.declare module_ ~parameters:0 in
      let body, arguments = Cranelift.block add ~parameters:2 in
      Cranelift.return body
        (Cranelift.binary body Cranelift.Add arguments.(0) arguments.(1));
      let body, _ = Cranelift.block entry ~parameters:0 in
      let left = Cranelift.iconst body 19 in
      let right = Cranelift.iconst body 23 in
      Cranelift.return body (Cranelift.call body add [| left; right |]);
      equal_word ~expected:42 (run_object module_ ~entry));
  it "should pass branch values through block parameters" (fun () ->
      List.iter
        (fun condition ->
          let module_ = Cranelift.create () in
          let entry = Cranelift.declare module_ ~parameters:0 in
          let first, _ = Cranelift.block entry ~parameters:0 in
          let yes, _ = Cranelift.block entry ~parameters:0 in
          let no, _ = Cranelift.block entry ~parameters:0 in
          let merge, parameters = Cranelift.block entry ~parameters:1 in
          Cranelift.branch first (Cranelift.iconst first condition) ~yes ~no;
          Cranelift.jump yes merge [| Cranelift.iconst yes 42 |];
          Cranelift.jump no merge [| Cranelift.iconst no 17 |];
          Cranelift.return merge parameters.(0);
          equal_word
            ~expected:(if condition = 0 then 17 else 42)
            (run_object module_ ~entry))
        [ 0; 1; -1 ]);
  it "should select signed words using a zero or nonzero condition" (fun () ->
      let owner = Cranelift.create () in
      let entry = Cranelift.declare owner ~parameters:1 in
      let body, params = Cranelift.block entry ~parameters:1 in
      let yes = Cranelift.iconst body min_int in
      let no = Cranelift.iconst body max_int in
      Cranelift.return body (Cranelift.select body params.(0) ~yes ~no);
      require
        (Test.contains (Cranelift.unary_dump owner ~entry) "select")
        "missing conditional word selection";
      (match Cranelift.unary owner ~entry with
      | None -> ()
      | Some code ->
          List.iter
            (fun condition ->
              assert_eq
                ~expected:(if condition = 0 then max_int else min_int)
                (Cranelift.invoke_unary code condition))
            [ 0; 1; -1; min_int; max_int ]);
      List.iter
        (fun condition ->
          let owner = Cranelift.create () in
          let entry = Cranelift.declare owner ~parameters:0 in
          let block, _ = Cranelift.block entry ~parameters:0 in
          let half = Cranelift.iconst block min_int in
          let yes = Cranelift.binary block Cranelift.Add half half in
          let no =
            Cranelift.binary block Cranelift.Sub yes (Cranelift.iconst block 1)
          in
          let test = Cranelift.iconst block condition in
          Cranelift.return block (Cranelift.select block test ~yes ~no);
          assert_eq ~show:Int64.to_string
            ~expected:(if condition = 0 then Int64.max_int else Int64.min_int)
            (run_object owner ~entry))
        [ 0; -1 ]);
  it "should keep signed and unsigned order in comparisons" (fun () ->
      (* A faulty comparison must still fail its own case. *)
      check_linked_words
        ~difference:(fun block actual expected ->
          Cranelift.binary block Cranelift.Sub actual expected)
        [
          (Cranelift.Equal, 0);
          (Cranelift.Not_equal, 1);
          (Cranelift.Signed_less, 1);
          (Cranelift.Unsigned_less, 0);
        ]
        (fun body condition ->
          let left = Cranelift.iconst body (-1) in
          let right = Cranelift.iconst body 1 in
          Cranelift.compare body condition left right));
  it "should give integer operations machine-word semantics" (fun () ->
      check_linked_words ~difference:not_equal
        [
          (Cranelift.Add, 18);
          (Cranelift.Sub, 8);
          (Cranelift.Mul, 65);
          (Cranelift.And, 5);
          (Cranelift.Or, 13);
          (Cranelift.Xor, 8);
        ]
        (fun body operation ->
          let left = Cranelift.iconst body 13 in
          let right = Cranelift.iconst body 5 in
          Cranelift.binary body operation left right);
      let module_ = Cranelift.create () in
      let entry = Cranelift.declare module_ ~parameters:0 in
      let body, _ = Cranelift.block entry ~parameters:0 in
      let max = Cranelift.iconst body max_int in
      let doubled = Cranelift.binary body Cranelift.Add max max in
      let two = Cranelift.iconst body 2 in
      Cranelift.return body (Cranelift.binary body Cranelift.Add doubled two);
      assert_eq ~show:Int64.to_string ~expected:Int64.min_int
        (run_object module_ ~entry));
  (* An arena entry stores n + 1 at offset 8, stores 99 under a false
     condition and reads back offsets 8, 16 and two wrapped offsets. *)
  let arena_entry ~bytes =
    let owner = Cranelift.create () in
    let entry = Cranelift.declare owner ~parameters:2 in
    let block, args = Cranelift.block entry ~parameters:2 in
    let input = args.(0) and arena = args.(1) in
    let word n = Cranelift.iconst block n in
    let next = Cranelift.binary block Cranelift.Add input (word 1) in
    Cranelift.store block ~arena ~condition:(word 1) (word 8) next;
    Cranelift.store block ~arena ~condition:(word 0) (word 16) (word 99);
    let at offset = Cranelift.load block ~arena offset in
    let sum =
      List.fold_left
        (fun total (offset, scale) ->
          Cranelift.binary block Cranelift.Add total
            (Cranelift.binary block Cranelift.Mul (at offset) (word scale)))
        (word 0)
        [
          (word 8, 1);
          (word 16, 1000);
          (word (bytes + 8), 1_000_000);
          (word 13, 1_000_000_000);
        ]
    in
    Cranelift.return block sum;
    (owner, entry)
  in
  it "should keep every arena access inside the arena" (fun () ->
      let bytes = 64 in
      let owner, entry = arena_entry ~bytes in
      require
        (String.length (Cranelift.arena_object owner ~entry ~bytes) > 64)
        "empty arena object";
      require
        (let dump = Cranelift.arena_dump owner ~entry ~bytes in
         Test.contains dump "band"
         && Test.contains dump "load.i64 notrap aligned")
        "missing address mask or trusted access";
      match Cranelift.arena_unary owner ~entry ~bytes with
      | None -> ()
      | Some code ->
          let arena =
            Bigarray.Array1.create Bigarray.char Bigarray.c_layout bytes
          in
          Bigarray.Array1.fill arena '\000';
          (* Offset bytes + 8 wraps to 8, and 13 rounds down to 8. *)
          assert_eq
            ~expected:(42 + (42 * 1_000_000) + (42 * 1_000_000_000))
            (Cranelift.invoke_arena code 41 arena);
          (* The false store reached only the scratch word at offset 0. *)
          assert_eq ~expected:'c' (Bigarray.Array1.get arena 0);
          assert_eq ~expected:'\000' (Bigarray.Array1.get arena 16);
          let small =
            Bigarray.Array1.create Bigarray.char Bigarray.c_layout 32
          in
          assert_eq ~expected:(-4) (Cranelift.invoke_arena code 41 small);
          assert_eq ~expected:(-4) (Cranelift.invoke_unary code 41));
  it "should refuse memory access outside an arena entry" (fun () ->
      (* The base must be the entry's arena parameter. *)
      let owner = Cranelift.create () in
      let entry = Cranelift.declare owner ~parameters:2 in
      let block, args = Cranelift.block entry ~parameters:2 in
      Cranelift.return block (Cranelift.load block ~arena:args.(0) args.(1));
      errors (fun () -> ignore (Cranelift.arena_object owner ~entry ~bytes:64));
      (* An entry without an arena cannot access memory. *)
      let owner = Cranelift.create () in
      let entry = Cranelift.declare owner ~parameters:1 in
      let block, args = Cranelift.block entry ~parameters:1 in
      Cranelift.return block (Cranelift.load block ~arena:args.(0) args.(0));
      errors (fun () -> ignore (Cranelift.unary_object owner ~entry));
      List.iter
        (fun bytes ->
          let owner, entry = arena_entry ~bytes:64 in
          raises ~expected:"Invalid_argument"
            ~matches:(function Invalid_argument _ -> true | _ -> false)
            (fun () -> ignore (Cranelift.arena_object owner ~entry ~bytes)))
        [ 0; 8; 48; (1 lsl 30) + 1; 1 lsl 31 ]);
  it "should emit a host object file" (fun () ->
      let module_, entry = constant 42 in
      let bytes = Cranelift.object_code module_ ~entry in
      require (String.length bytes > 64) "object output is empty";
      let magic = String.sub bytes 0 4 in
      require
        (magic = "\127ELF" || magic = "\207\250\237\254")
        "output is neither ELF64 nor Mach-O64";
      equal_word ~expected:42 (run_object module_ ~entry));
  it "should link and run emitted objects without the adapter" (fun () ->
      Exec.with_directory (fun directory ->
          let object_path = Filename.concat directory "module.o" in
          let source_path = Filename.concat directory "main.c" in
          let executable = Filename.concat directory "program" in
          let module_, entry = constant 42 in
          let write path text =
            Out_channel.with_open_bin path (fun channel ->
                output_string channel text)
          in
          write object_path (Cranelift.object_code module_ ~entry);
          write source_path
            "#include <stdint.h>\n\
             extern int64_t agx_entry(void);\n\
             int main(void) { return agx_entry() == 42 ? 0 : 1; }\n";
          let linked =
            Exec.run [ "cc"; source_path; object_path; "-o"; executable ]
          in
          require (linked.status = Exec.Exited 0) linked.stderr;
          let ran = Exec.run [ executable ] in
          require (ran.status = Exec.Exited 0) ran.stderr));
  it "should snapshot verified SSA, branch arguments, and calls in CLIF"
    (fun () ->
      let module_ = Cranelift.create () in
      let add = Cranelift.declare module_ ~parameters:2 in
      let entry = Cranelift.declare module_ ~parameters:0 in
      let body, args = Cranelift.block add ~parameters:2 in
      Cranelift.return body
        (Cranelift.binary body Cranelift.Add args.(0) args.(1));
      let first, _ = Cranelift.block entry ~parameters:0 in
      let yes, _ = Cranelift.block entry ~parameters:0 in
      let no, _ = Cranelift.block entry ~parameters:0 in
      let merge, args = Cranelift.block entry ~parameters:1 in
      let zero = Cranelift.iconst first 0 in
      let one = Cranelift.iconst first 1 in
      let condition = Cranelift.compare first Cranelift.Signed_less zero one in
      Cranelift.branch first condition ~yes ~no;
      Cranelift.jump yes merge [| Cranelift.iconst yes 40 |];
      Cranelift.jump no merge [| Cranelift.iconst no 17 |];
      let two = Cranelift.iconst merge 2 in
      Cranelift.return merge (Cranelift.call merge add [| args.(0); two |]);
      let snapshot = Cranelift.dump module_ ~entry in
      equal_word ~expected:42 (run_object module_ ~entry);
      equal_string ~expected:snapshot (Cranelift.dump module_ ~entry);
      let host = Exec.run [ "uname"; "-sm" ] in
      require (host.status = Exec.Exited 0) host.stderr;
      let file =
        match String.trim host.stdout with
        | "Darwin arm64" | "Darwin aarch64" -> "clif_apple_aarch64.snap"
        | "Darwin x86_64" | "Linux x86_64" | "Linux aarch64" | "Linux arm64" ->
            "clif_system_v.snap"
        | host -> failwith ("unsupported CLIF snapshot host " ^ host)
      in
      let file = ".snap/" ^ file in
      Snap.check ~file ~path:("lib/cranelift/" ^ file) snapshot);
  it "should detect a changed instruction in a separate module" (fun () ->
      let dump number =
        let module_, entry = constant number in
        Cranelift.dump module_ ~entry
      in
      let first = dump 42 in
      equal_string ~expected:first (dump 42);
      require (first <> dump 43) "a changed constant produced identical IR";
      require
        (Test.contains (dump min_int) (Printf.sprintf "iconst.i64 %d" min_int))
        "the signed immediate changed in the dump");
  it "should dump a verified loop without executing it" (fun () ->
      let module_ = Cranelift.create () in
      let entry = Cranelift.declare module_ ~parameters:0 in
      let first, _ = Cranelift.block entry ~parameters:0 in
      let loop, _ = Cranelift.block entry ~parameters:0 in
      Cranelift.jump first loop [||];
      Cranelift.jump loop loop [||];
      require
        (Test.contains
           (Cranelift.dump module_ ~entry)
           "block1:\n    jump block1\n")
        "the loop backedge is missing");
  it "should refuse a dump larger than its snapshot limit" (fun () ->
      let module_ = Cranelift.create () in
      let entry = Cranelift.declare module_ ~parameters:0 in
      let body, _ = Cranelift.block entry ~parameters:0 in
      for _ = 1 to 50_000 do
        ignore (Cranelift.iconst body 0)
      done;
      Cranelift.return body (Cranelift.iconst body 0);
      raises ~expected:"Cranelift dump exceeds the byte limit"
        ~matches:(function
          | Cranelift.Error "Cranelift dump exceeds the byte limit" -> true
          | _ -> false)
        (fun () -> ignore (Cranelift.dump module_ ~entry)));
  it "should reject foreign owners, wrong arity, and unterminated blocks"
    (fun () ->
      let module_, entry = constant 42 in
      let foreign, other = constant 17 in
      errors (fun () -> ignore (run_object foreign ~entry));
      let incomplete = Cranelift.declare module_ ~parameters:0 in
      let body, _ = Cranelift.block incomplete ~parameters:0 in
      errors (fun () -> ignore (run_object module_ ~entry));
      errors (fun () -> ignore (Cranelift.call body other [||]));
      errors (fun () ->
          ignore (Cranelift.call body entry [| Cranelift.iconst body 0 |]));
      Cranelift.return body (Cranelift.iconst body 0);
      errors (fun () -> ignore (Cranelift.iconst body 1)));
  it "should enforce word limits before growing buffers" (fun () ->
      invalid_argument (fun () -> ignore (Cranelift.create ~max_words:3 ()));
      let module_ = Cranelift.create ~max_words:10 () in
      let entry = Cranelift.declare module_ ~parameters:0 in
      let body, _ = Cranelift.block entry ~parameters:0 in
      errors (fun () -> ignore (Cranelift.iconst body 42));
      errors (fun () -> ignore (run_object module_ ~entry)));
  it "should reject values that do not dominate their uses" (fun () ->
      let module_, entry = constant 42 in
      let invalid = Cranelift.declare module_ ~parameters:0 in
      let first, _ = Cranelift.block invalid ~parameters:0 in
      let yes, _ = Cranelift.block invalid ~parameters:0 in
      let no, _ = Cranelift.block invalid ~parameters:0 in
      Cranelift.branch first (Cranelift.iconst first 1) ~yes ~no;
      let only_yes = Cranelift.iconst yes 42 in
      Cranelift.return yes only_yes;
      Cranelift.return no only_yes;
      errors (fun () -> ignore (run_object module_ ~entry));
      errors (fun () -> ignore (Cranelift.dump module_ ~entry)));
  it "should give each domain an independent object" (fun () ->
      let jobs =
        Parallel.map ~max_workers:4
          (fun offset ->
            let module_, entry = constant (offset + 40) in
            Cranelift.object_code module_ ~entry)
          [ 0; 1; 2; 3 ]
        |> List.map Object_runner_test.run
      in
      List.iteri
        (fun offset value -> equal_word ~expected:(offset + 40) value)
        jobs)

let () =
  run ();
  Cranelift_division_test.run ()
