(* Measure only emission. Prepare each lifted program once and compare every
   result, including all host metadata, outside the timed batches. *)
let prepare path =
  let source = In_channel.with_open_bin path In_channel.input_all in
  let module_name = Filename.basename path |> Filename.remove_extension in
  let checked =
    match Check.run ~path (Source.of_string source) with
    | Ok checked -> checked
    | Error (d : Check.diagnostic) -> failwith d.message
  in
  let program =
    match Erase.lower checked ~module_name with
    | Ok program -> Erase.lift program
    | Error message -> failwith message
  in
  let exports =
    List.map
      (fun (export : Erase.export) -> (export.name, export.target))
      (Erase.exports program)
  in
  let emit strings names () =
    match Wasm_emit.emit ~strings ~names ~exports program with
    | Error message -> failwith message
    | Ok output -> output
  in
  [
    (module_name ^ "_js", emit Wasm_emit.Js_strings true);
    (module_name ^ "_owned", emit Wasm_emit.Owned_strings false);
  ]

let () =
  let directory = Sys.argv.(1) in
  let iterations = int_of_string Sys.argv.(2) in
  let paths = Array.sub Sys.argv 3 (Array.length Sys.argv - 3) in
  let jobs = Array.to_list paths |> List.concat_map prepare in
  let expected =
    List.map
      (fun (name, emit) ->
        let output = emit () in
        Out_channel.with_open_bin (Filename.concat directory name)
          (fun channel ->
            Marshal.to_channel channel output [ Marshal.No_sharing ]);
        (emit, output))
      jobs
  in
  let round () =
    List.iter (fun (emit, _) -> ignore (Sys.opaque_identity (emit ()))) expected
  in
  for _ = 1 to 10 do
    round ()
  done;
  Gc.full_major ();
  let bytes = Gc.allocated_bytes () in
  let start = Sys.time () in
  for _ = 1 to iterations do
    round ()
  done;
  let elapsed = Sys.time () -. start in
  let allocated = Gc.allocated_bytes () -. bytes in
  List.iter
    (fun (emit, output) ->
      if emit () <> output then failwith "unstable emitter output")
    expected;
  Printf.printf "%d,%d,%.6f,%.0f\n" (List.length jobs) iterations elapsed
    allocated
