exception Worker_failed of string

let available () = Multicore.max_domains ()

let map_with (type (a : immutable_data) (b : immutable_data) s) ?max_workers
    ~(init : (unit -> s) @ portable) (f : (s -> a -> b) @ portable)
    (items : a list) : b list =
  let limit =
    match max_workers with
    | None -> available ()
    | Some limit ->
        if limit <= 0 then invalid_arg "Parallel.map: max_workers";
        limit
  in
  let count = List.length items in
  let workers = min count limit in
  (* A worker whose state cannot be made fails the items it claims. *)
  let state () =
    match init () with
    | state -> Ok state
    | exception exn -> Error (Printexc.to_string exn)
  in
  let outcome state item =
    match state with
    | Error _ as failure -> failure
    | Ok state -> (
        match f state item with
        | value -> Ok value
        | exception exn -> Error (Printexc.to_string exn))
  in
  let value = function
    | Ok value -> value
    | Error message -> raise (Worker_failed message)
  in
  (* One worker behaves like several: every item runs, then the first failure
     in list order is raised. *)
  (* Each worker claims once beyond the last batch before it stops. *)
  if workers = 0 then []
  else if workers = 1 || count > min Sys.max_array_length (max_int / 2) then
    List.map value (List.map (outcome (state ())) items)
  else
    let input = Iarray.of_list items in
    let results : (b, string) result or_null Atomic.t iarray =
      Iarray.init count (fun _ -> Atomic.make Null)
    in
    (* Leave small inputs finely divisible and amortize atomic claims on
       larger inputs while keeping enough batches for an uneven workload. *)
    let batch = min 16 (max 1 (count / workers / 16)) in
    let batches = ((count - 1) / batch) + 1 in
    let next = Atomic.make 0 in
    let finished = Semaphore.Counting.make 0 in
    let (work @ portable) () =
      let state = state () in
      (* Each claim owns a contiguous batch and publishes directly to its
         output slots. *)
      let rec loop () =
        let block = Atomic.fetch_and_add next 1 in
        if block < batches then (
          let first = block * batch in
          let stop = min count (first + batch) in
          for index = first to stop - 1 do
            let item = Iarray.get input index in
            Atomic.set (Iarray.get results index) (This (outcome state item))
          done;
          loop ())
      in
      loop ();
      Semaphore.Counting.release finished
    in
    (* The calling domain works too, so progress never depends on a spawn. *)
    let spawned = ref 0 in
    for _ = 2 to workers do
      match Multicore.spawn work () with
      | Multicore.Spawned -> incr spawned
      | Multicore.Failed ((), _, _) -> ()
      | exception Sys_error _ -> ()
    done;
    work ();
    for _ = 0 to !spawned do
      Semaphore.Counting.acquire finished
    done;
    List.init count (fun index ->
        match Atomic.get (Iarray.get results index) with
        | This result -> value result
        | Null -> failwith "Parallel.map: missing result")

let map ?max_workers f items =
  map_with ?max_workers ~init:(fun () -> ()) (fun () item -> f item) items
