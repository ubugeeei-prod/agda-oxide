(* Run workloads: verify checksums, time batches, count document work, and
   sample allocations. *)

let check_checksum workload iterations actual =
  Bench.check_checksum ~name:workload.Workloads.name ~iterations
    ~results:workload.results actual

let read_work workload run =
  match workload.Workloads.document_work with
  | None -> (run (), None)
  | Some work ->
      let before = work.Workloads.statistics () in
      let result = run () in
      let after = work.statistics () in
      let scans = after.scans - before.scans in
      let parses = after.parses - before.parses in
      let checks = after.checks - before.checks in
      if work.expect_reuse && (scans <> 0 || parses <> 0 || checks <> 0) then
        failwith (workload.name ^ ": recomputed an unchanged document");
      (result, Some (scans, parses, checks))

let measure ~report_work iterations sample workload =
  let measured, counters =
    read_work workload (fun () ->
        Bench.measure ~iterations workload.Workloads.run)
  in
  check_checksum workload iterations measured.result;
  Printf.printf "%s,%d,%d,%Ld,%.0f,%.0f,%.6f,%d" workload.name sample iterations
    measured.wall_ns measured.cpu_ns measured.allocated_bytes
    (measured.allocated_bytes /. float_of_int iterations)
    measured.result;
  (if report_work then
     match counters with
     | None -> print_string ",,,"
     | Some (scans, parses, checks) ->
         Printf.printf ",%d,%d,%d" scans parses checks);
  print_newline ()

let benchmark ~report_work ~iterations ~warmup ~runs selected =
  List.iter
    (fun workload ->
      for _ = 1 to warmup do
        check_checksum workload iterations (workload.Workloads.run iterations)
      done)
    selected;
  Printf.printf
    "workload,sample,iterations,wall_ns,cpu_ns,allocated_bytes,bytes_per_op,checksum%s\n"
    (if report_work then ",scans,parses,checks" else "");
  for sample = 1 to runs do
    List.iter (measure ~report_work iterations sample) selected
  done

let profile ~iterations ~sampling_rate workload =
  check_checksum workload iterations (workload.Workloads.run iterations);
  let checksum, stacks =
    Bench.sample_allocations ~sampling_rate ~iterations workload.run
  in
  check_checksum workload iterations checksum;
  let total =
    List.fold_left (fun total (_, samples) -> total + samples) 0 stacks
  in
  Printf.printf
    "profile: workload=%s iterations=%d sampling_rate=%g checksum=%d \
     word_samples=%d\n"
    workload.name iterations sampling_rate checksum total;
  List.iter
    (fun (((heap : Bench.heap), stack), samples) ->
      let heap = match heap with Minor -> "minor" | Major -> "major" in
      let frames = Printexc.raw_backtrace_to_string stack in
      Printf.printf "heap=%s word_samples=%d\n%s" heap samples
        (if frames = "" then "  <no debug frames>\n" else frames))
    stacks
