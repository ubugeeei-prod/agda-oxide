let describe, assert_eq = Test.(describe, assert_eq)
let require, equal_int, equal_string = Test.(require, equal_int, equal_string)
let fail, contains = Test.(fail, contains)

let () =
  describe "bench" @@ fun it ->
  let executable =
    match Array.to_list Sys.argv with
    | [ _; path ] -> Exec.absolute path
    | _ -> fail "bench_test expects the benchmark executable"
  in
  let invoke arguments =
    let result = Exec.run (executable :: arguments) in
    require (result.status = Exec.Exited 0) (result.stdout ^ result.stderr);
    result.stdout
  in
  let rows text =
    String.split_on_char '\n' text
    |> List.filter (fun line -> line <> "")
    |> List.map (fun line -> Array.of_list (String.split_on_char ',' line))
  in
  it "should count one specialized split per measured field selection"
    (fun () ->
      List.iter
        (fun (mode, expected) ->
          match rows (invoke [ "jit-trial"; "field-" ^ mode; "8" ]) with
          | [ row ] -> equal_int ~expected (int_of_string row.(5))
          | _ -> fail "expected one trial row")
        [ ("reference", 0); ("projection", 8) ]);
  it "should record checked family reductions and native confirmations"
    (fun () ->
      let module WordSelect = Word_select in
      match rows (invoke [ "jit-trial"; "native"; "2" ]) with
      | [ row ] ->
          equal_int ~expected:7 (Array.length row);
          equal_string ~expected:"native" row.(0);
          equal_int ~expected:2 (int_of_string row.(1));
          require
            (int_of_string row.(5) >= 512
            && int_of_string row.(6)
               > 0
               = Option.is_some (WordSelect.compile ~if_false:0 ~if_true:1))
            "missing type-family evidence"
      | _ -> fail "expected one trial row");
  let number row column = float_of_string row.(column) in
  let integer row column = int_of_string row.(column) in
  let samples text ~iterations ~runs ~workloads inspect =
    match rows text with
    | [] -> fail "missing CSV header"
    | header :: rows ->
        let counts = Hashtbl.create 16 in
        List.iter
          (fun row ->
            equal_int ~expected:iterations (integer row 2);
            require (number row 3 > 0.) "nonpositive wall measurement";
            require (number row 4 >= 0.) "negative CPU measurement";
            require (number row 5 >= 0.) "negative allocation measurement";
            let previous =
              Option.value ~default:0 (Hashtbl.find_opt counts row.(0))
            in
            Hashtbl.replace counts row.(0) (previous + 1);
            inspect row)
          rows;
        equal_int ~expected:workloads (Hashtbl.length counts);
        Hashtbl.iter (fun _ count -> equal_int ~expected:runs count) counts;
        header
  in
  it "should handle small workloads" (fun () ->
      let output =
        invoke
          [ "bench"; "--iterations"; "1024"; "--warmup"; "0"; "--runs"; "2" ]
      in
      let inspect row =
        let name = row.(0) in
        let checksum = integer row 7 in
        if String.starts_with ~prefix:"scan_" name then (
          let expected =
            if String.ends_with ~suffix:"_early" name then 2560
            else if String.ends_with ~suffix:"_late" name then 1046016
            else if String.ends_with ~suffix:"_miss" name then 1048576
            else fail "unknown scanner workload"
          in
          equal_int ~expected checksum;
          require (number row 5 <= 512.) "scanner allocated per operation")
        else if name = "source_equal" then (
          equal_int ~expected:512 checksum;
          require
            (number row 5 <= 512.)
            "source comparison allocated per operation")
        else if name = "source_copy" then (
          equal_int ~expected:512 checksum;
          require (number row 6 > 8.) "copy allocation disappeared")
        else if String.starts_with ~prefix:"check_" name then (
          equal_int ~expected:2560 checksum;
          if name = "check_cached" || name = "check_noop_update" then
            require
              (number row 5 <= 512.)
              "cached checking allocated per operation"
          else
            require (number row 6 > 8.) "fresh checking allocation disappeared")
        else fail ("unknown workload: " ^ name)
      in
      let header =
        samples output ~iterations:1024 ~runs:2 ~workloads:12 inspect
      in
      equal_string
        ~expected:
          "workload,sample,iterations,wall_ns,cpu_ns,allocated_bytes,bytes_per_op,checksum"
        (String.concat "," (Array.to_list header)));
  it "should handle partial cycles" (fun () ->
      match
        rows
          (invoke
             [
               "bench";
               "scan_scalar_early";
               "--iterations";
               "5";
               "--warmup";
               "0";
               "--runs";
               "1";
             ])
      with
      | [ _; row ] -> equal_int ~expected:11 (integer row 7)
      | _ -> fail "unexpected partial-cycle sample count");
  it "should handle incremental query work" (fun () ->
      let output =
        invoke
          [ "bench-agda"; "--iterations"; "3"; "--warmup"; "0"; "--runs"; "2" ]
      in
      let names =
        [
          "agda_lex";
          "agda_parse";
          "agda_typing";
          "agda_check";
          "agda_warm";
          "agda_noop";
          "agda_edit";
          "agda_solve_8";
          "agda_solve_32";
          "agda_solve_128";
          "agda_solve_512";
          "agda_solve_reverse_8";
          "agda_solve_reverse_32";
          "agda_solve_reverse_128";
          "agda_solve_reverse_512";
          "agda_implicit_32";
        ]
      in
      let inspect row =
        let name = row.(0) in
        require (List.mem name names) "unknown checking stage";
        if name = "agda_lex" then
          require (integer row 7 > 384) "missing token checksum"
        else if String.starts_with ~prefix:"agda_solve_" name then
          equal_int ~expected:3 (integer row 7)
        else if name = "agda_implicit_32" then
          equal_int ~expected:6 (integer row 7)
        else equal_int ~expected:384 (integer row 7);
        if name = "agda_warm" || name = "agda_noop" then
          List.iter
            (fun column -> equal_int ~expected:0 (integer row column))
            [ 8; 9; 10 ];
        if name = "agda_edit" then (
          require
            (integer row 8 >= 0 && integer row 9 >= 0)
            "negative query counts";
          equal_int ~expected:3 (integer row 10))
      in
      let header = samples output ~iterations:3 ~runs:2 ~workloads:16 inspect in
      equal_string ~expected:"scans" header.(8);
      equal_string ~expected:"parses" header.(9);
      equal_string ~expected:"checks" header.(10));
  it "should handle sampled source locations" (fun () ->
      let output =
        invoke
          [
            "profile";
            "source_copy";
            "--iterations";
            "64";
            "--sampling-rate";
            "1";
          ]
      in
      let prefix =
        "profile: workload=source_copy iterations=64 sampling_rate=1 \
         checksum=32 word_samples="
      in
      (match String.split_on_char '\n' output with
      | header :: _ when String.starts_with ~prefix header ->
          let count =
            String.sub header (String.length prefix)
              (String.length header - String.length prefix)
            |> int_of_string
          in
          require (count > 0) "missing allocation samples"
      | _ -> fail "missing profile header");
      require
        (contains output "source.ml" || contains output "copy_slice")
        "sampled source locations disappeared");
  it "should ensure that invalid arguments fail" (fun () ->
      List.iter
        (fun arguments ->
          require
            ((Exec.run (executable :: arguments)).status = Exec.Exited 2)
            "invalid benchmark arguments succeeded")
        [
          [ "bench"; "missing_workload" ];
          [ "bench"; "--iterations"; "0" ];
          [ "bench-agda"; "scan_scalar_early" ];
          [ "profile" ];
          [ "profile"; "source_copy"; "--sampling-rate"; "nan" ];
        ]);
  it "should publish dashboards only from verified source snapshots" (fun () ->
      Exec.with_directory (fun directory ->
          let path name = Filename.concat directory name in
          let write name text =
            Out_channel.with_open_bin (path name) (fun channel ->
                output_string channel text)
          in
          write "source" "verified source";
          let hashes = Exec.run [ "sha256sum"; path "source" ] in
          assert_eq ~expected:(Exec.Exited 0) hashes.status;
          write "verification.json"
            (Printf.sprintf
               "{\"schema\":1,\"date\":\"2026-12-10\",\"modules\":1,\"specifications\":1,\"tested_modules\":1,\"native_cases\":1,\"source_hashes\":%S}"
               hashes.stdout);
          write "compatibility.json"
            "{\"schema\":1,\"compiler_revision\":\"f102778\",\"working_tree\":false,\"summary\":{\"date\":\"2026-12-10\",\"total\":10,\"accepted\":1,\"incomplete\":0}}";
          write "serial.csv"
            "workload,pair,order,variant,wall_ns,instructions,cycles,peak_rss_bytes\n\
             properties_32,1,1,before,12000000000,3,4,5\n\
             properties_32,1,2,after,1000000000,3,4,5\n";
          let arguments =
            "dashboard"
            :: List.map path
                 [
                   "verification.json";
                   "compatibility.json";
                   "serial.csv";
                   "dashboard.svg";
                 ]
          in
          ignore (invoke arguments);
          let read () =
            In_channel.with_open_bin (path "dashboard.svg") In_channel.input_all
          in
          let published = read () in
          require (contains published "<svg ") "missing SVG publication";
          require
            (contains published "Before · 12.00 s")
            "missing serial comparison";
          write "source" "changed source";
          let result = Exec.run (executable :: arguments) in
          assert_eq ~expected:(Exec.Exited 1) result.status;
          assert_eq ~expected:true (contains result.stderr "snapshot changed");
          assert_eq ~show:Fun.id ~expected:published (read ());
          write "verification.json" "{";
          assert_eq ~expected:(Exec.Exited 1)
            (Exec.run (executable :: arguments)).status;
          assert_eq ~show:Fun.id ~expected:published (read ())))
