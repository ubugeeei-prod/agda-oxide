let describe, require, equal_int = Test.(describe, require, equal_int)
let raises, invalid_argument = Test.(raises, invalid_argument)

let () =
  describe "parallel" @@ fun it ->
  it "should ensure that results keep the order of the items" (fun () ->
      let items = List.init 1000 Fun.id in
      require
        (Parallel.map (fun n -> n * n) items = List.map (fun n -> n * n) items)
        "integers came back in another order";
      let words = List.init 300 (fun index -> String.make (index mod 7) 'a') in
      require
        (Parallel.map String.length words = List.map String.length words)
        "strings came back in another order";
      require (Parallel.map (fun n -> n + 1) [] = []) "the empty list";
      require (Parallel.map (fun n -> n + 1) [ 41 ] = [ 42 ]) "one item");
  it "should ensure that every item is processed exactly once" (fun () ->
      let calls = Atomic.make 0 in
      let items = List.init 500 Fun.id in
      let sum =
        List.fold_left ( + ) 0
          (Parallel.map
             (fun n ->
               Atomic.incr calls;
               n)
             items)
      in
      equal_int ~expected:500 (Atomic.get calls);
      equal_int ~expected:(499 * 500 / 2) sum);
  it "should process every item in the final partial batch" (fun () ->
      let items = List.init 515 Fun.id in
      let square n = n * n in
      require
        (Parallel.map ~max_workers:2 square items = List.map square items)
        "the final partial batch changed the ordered output");
  it "should fill every slot at each batch size boundary" (fun () ->
      (* Conformance with `covers` in parallel.agda: the batches below
         (count - 1) / batch + 1 hold every index exactly once, so no slot is
         left empty and none is written twice. *)
      let counts =
        List.init 39 (fun index -> index + 2)
        @ [ 63; 64; 65; 95; 96; 97; 511; 512; 513; 527; 528; 529 ]
      in
      List.iter
        (fun count ->
          let calls = Atomic.make 0 in
          let items = List.init count Fun.id in
          let mapped =
            Parallel.map ~max_workers:2
              (fun n ->
                Atomic.incr calls;
                n + 1)
              items
          in
          require
            (mapped = List.map (fun n -> n + 1) items)
            "a slot was missing or out of order";
          equal_int ~expected:count (Atomic.get calls))
        counts);
  it "should start a second worker when two are available" (fun () ->
      (* A single worker can claim every batch before the other runs.
         Observe both initializers, even when they share a domain. *)
      let caller = Thread.id (Thread.self ()) in
      let local = Atomic.make 0 and remote = Atomic.make 0 in
      let workers = min 2 (Parallel.available ()) in
      let items =
        Parallel.map_with ~max_workers:workers
          ~init:(fun () ->
            Atomic.incr
              (if Thread.id (Thread.self ()) = caller then local else remote))
          (fun () n -> n + 1)
          [ 1; 2 ]
      in
      require (items = [ 2; 3 ]) "unexpected results";
      equal_int ~expected:1 (Atomic.get local);
      equal_int ~expected:(workers - 1) (Atomic.get remote));
  it "should ensure that one worker stays on the calling domain" (fun () ->
      let here = Multicore.current_domain () in
      let domains =
        Parallel.map ~max_workers:1
          (fun _ -> Multicore.current_domain ())
          (List.init 20 Fun.id)
      in
      require
        (List.for_all (fun domain -> domain = here) domains)
        "one worker left the calling domain");
  it "should ensure that a failure is raised after every item ran" (fun () ->
      let calls = Atomic.make 0 in
      let items = List.init 100 Fun.id in
      raises ~expected:"the first failure in list order"
        ~matches:(function
          | Parallel.Worker_failed message -> message = {|Failure("item 30")|}
          | _ -> false)
        (fun () ->
          ignore
            (Parallel.map
               (fun n ->
                 Atomic.incr calls;
                 if n = 30 || n = 70 then failwith (Printf.sprintf "item %d" n);
                 n)
               items));
      equal_int ~expected:100 (Atomic.get calls);
      (* One worker fails the same way, also only after every item ran. *)
      let calls = Atomic.make 0 in
      raises ~expected:"the same failure with one worker"
        ~matches:(function
          | Parallel.Worker_failed message -> message = {|Failure("item 30")|}
          | _ -> false)
        (fun () ->
          ignore
            (Parallel.map ~max_workers:1
               (fun n ->
                 Atomic.incr calls;
                 if n = 30 || n = 70 then failwith (Printf.sprintf "item %d" n);
                 n)
               items));
      equal_int ~expected:100 (Atomic.get calls));
  it "should give every worker a state that no other worker touches" (fun () ->
      (* Workers are systhreads and can be scheduled on the same domain. *)
      let thread () = Thread.id (Thread.self ()) in
      let items = List.init 400 Fun.id in
      let seen =
        Parallel.map_with
          ~init:(fun () -> (thread (), ref 0))
          (fun (owner, count) _ : (int * int * int) ->
            incr count;
            (owner, thread (), !count))
          items
        |> List.map (fun (owner, worker, count) ->
               equal_int ~expected:owner worker;
               (worker, count))
      in
      equal_int ~expected:400 (List.length seen);
      let workers = List.sort_uniq Int.compare (List.map fst seen) in
      List.iter
        (fun worker ->
          let counts =
            List.filter_map
              (fun (other, count) ->
                if other = worker then Some count else None)
              seen
            |> List.sort Int.compare
          in
          require
            (counts = List.init (List.length counts) (fun index -> index + 1))
            "a state was shared between workers")
        workers);
  it "should keep one state when there is one worker" (fun () ->
      require
        (Parallel.map_with ~max_workers:1
           ~init:(fun () -> ref 0)
           (fun count n ->
             count := !count + n;
             !count)
           [ 1; 2; 3; 4 ]
        = [ 1; 3; 6; 10 ])
        "the items of one worker did not share its state");
  it "should skip state initialization when there are no items" (fun () ->
      let calls = Atomic.make 0 in
      require
        (Parallel.map_with
           ~init:(fun () -> Atomic.incr calls)
           (fun () n -> n)
           []
        = [])
        "the empty list";
      equal_int ~expected:0 (Atomic.get calls));
  it "should fail the items of a worker whose state cannot be made" (fun () ->
      let calls = Atomic.make 0 in
      List.iter
        (fun max_workers ->
          raises ~expected:"the failure of the state"
            ~matches:(function
              | Parallel.Worker_failed message ->
                  message = {|Failure("no state")|}
              | _ -> false)
            (fun () ->
              ignore
                (Parallel.map_with ~max_workers
                   ~init:(fun () -> failwith "no state")
                   (fun () n ->
                     Atomic.incr calls;
                     n)
                   (List.init 50 Fun.id))))
        [ 1; 4 ];
      equal_int ~expected:0 (Atomic.get calls));
  it "should ensure that the number of workers is validated" (fun () ->
      invalid_argument (fun () ->
          ignore
            (Parallel.map_with ~max_workers:0
               ~init:(fun () -> ())
               (fun () n -> n)
               [ 1; 2 ]));
      invalid_argument (fun () ->
          ignore (Parallel.map ~max_workers:0 (fun n -> n) [ 1; 2 ]));
      invalid_argument (fun () ->
          ignore (Parallel.map ~max_workers:(-1) (fun n -> n) [ 1; 2 ]));
      invalid_argument (fun () ->
          ignore (Parallel.map ~max_workers:0 (fun n -> n) []));
      require (Parallel.available () >= 1) "no domain is available";
      (* More workers than items is not an error. *)
      require
        (Parallel.map ~max_workers:64 (fun n -> n) [ 1; 2 ] = [ 1; 2 ])
        "two items")
