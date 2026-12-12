let read_file file = In_channel.with_open_bin file In_channel.input_all

let measure output errors mode name count binary =
  let root =
    ".x/fixtures/git/"
    ^ if name.[0] = 'C' then "cubical" else "standard_library/src"
  in
  let path = root ^ "/" ^ name ^ ".agda" in
  let command =
    [|
      binary;
      "check";
      "--jobs";
      "1";
      "--eval-mode";
      mode;
      "--include";
      root;
      path;
    |]
  in
  let open Unix in
  let file path = openfile path [ O_WRONLY; O_TRUNC ] 0o600 in
  let stdout = file output and stderr = file errors in
  let start = gettimeofday () in
  let child = create_process binary command stdin stdout stderr in
  close stdout;
  close stderr;
  let _, status = waitpid [] child in
  let elapsed = gettimeofday () -. start in
  let summary = read_file output and metrics = String.trim (read_file errors) in
  if
    status <> WEXITED 0
    || summary <> Printf.sprintf "checked %s (%d definitions)\n" path count
  then failwith (summary ^ metrics);
  if List.length (String.split_on_char ',' metrics) <> 5 then failwith metrics;
  (elapsed, metrics)

let () =
  let rounds = int_of_string Sys.argv.(1) and mode = Sys.argv.(2) in
  let binaries =
    List.init (Array.length Sys.argv - 3) (fun i -> Sys.argv.(i + 3))
  in
  let roots =
    [
      ("Cubical/Foundations/Cubes", 42);
      ("Cubical/Foundations/Cubes/Subtypes", 24);
      ("Cubical/Categories/Constructions/Slice/Base", 126);
      ("Cubical/Categories/Isomorphism", 78);
      ("Cubical/Categories/Displayed/BinProduct", 58);
      ("Cubical/Foundations/HLevels", 195);
      ("Data/Nat/Properties", 2099);
    ]
  in
  let out = Filename.temp_file "check" ".out"
  and err = Filename.temp_file "check" ".err" in
  Fun.protect
    ~finally:(fun () ->
      Sys.remove out;
      Sys.remove err)
    (fun () ->
      print_endline
        "round,mode,module,variant,seconds,fuel_left,family_hits,native_hits,cpu_seconds,allocated_bytes";
      let order round xs = if round mod 2 = 0 then xs else List.rev xs in
      for round = 0 to rounds do
        List.iter
          (fun (name, count) ->
            List.iter
              (fun binary ->
                let elapsed, metrics = measure out err mode name count binary in
                if round > 0 then
                  Printf.printf "%d,%s,%s,%s,%.6f,%s\n%!" round mode name
                    (Filename.remove_extension (Filename.basename binary))
                    elapsed metrics)
              (order round binaries))
          (order round roots)
      done)
