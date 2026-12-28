(* Representative unary natural programs for the JIT and AOT backends.
   Each program pairs checked source with an OCaml reference and a batch
   of 4,096 inputs. Every timed batch is compared with the reference. *)

type program = {
  name : string;
  body : string;
  reference : int -> int;
  input : int -> int;
}

let header = "module sample where\nimport Agda.Builtin.Nat as N\n"
let front_end = Nat_erased.front_end
let rec factorial n = if n = 0 then 1 else n * factorial (n - 1)

let fibonacci n =
  let rec go a b n = if n = 0 then a else go b (a + b) (n - 1) in
  go 0 1 n

let rec power b n = if n = 0 then 1 else b * power b (n - 1)
let triangle n = n * (n + 1) / 2

let programs =
  [
    {
      name = "factorial";
      body =
        "main : N.Nat → N.Nat\n\
         main N.zero = 1\n\
         main (N.suc k) = N._*_ (N.suc k) (main k)\n";
      reference = factorial;
      input = (fun i -> i mod 21);
    };
    {
      name = "fibonacci_tail";
      body =
        "fib : N.Nat → N.Nat → N.Nat → N.Nat\n\
         fib a b N.zero = a\n\
         fib a b (N.suc n) = fib b (N._+_ a b) n\n\
         main : N.Nat → N.Nat\n\
         main n = fib 0 1 n\n";
      reference = fibonacci;
      input = (fun i -> i mod 90);
    };
    {
      name = "fibonacci_direct";
      body =
        "fib : N.Nat → N.Nat\n\
         fib N.zero = 0\n\
         fib (N.suc N.zero) = 1\n\
         fib (N.suc (N.suc n)) = N._+_ (fib (N.suc n)) (fib n)\n\
         main : N.Nat → N.Nat\n\
         main n = fib n\n";
      reference = fibonacci;
      input = (fun i -> i mod 90);
    };
    {
      name = "power";
      body =
        "pow : N.Nat → N.Nat → N.Nat\n\
         pow b N.zero = 1\n\
         pow b (N.suc k) = N._*_ b (pow b k)\n\
         main : N.Nat → N.Nat\n\
         main n = pow n n\n";
      reference = (fun n -> power n n);
      input = (fun i -> i mod 16);
    };
    {
      name = "sum";
      body =
        "sum : N.Nat → N.Nat\n\
         sum N.zero = 0\n\
         sum (N.suc k) = N._+_ (N.suc k) (sum k)\n\
         main : N.Nat → N.Nat\n\
         main n = sum n\n";
      reference = triangle;
      input = Fun.id;
    };
    {
      name = "series";
      body =
        "series : N.Nat → N.Nat → N.Nat → N.Nat\n\
         series a d N.zero = a\n\
         series a d (N.suc k) = N._+_ a (series (N._+_ a d) d k)\n\
         main : N.Nat → N.Nat\n\
         main n = series 2 n n\n";
      reference = (fun n -> ((n + 1) * 2) + (n * triangle n));
      input = Fun.id;
    };
    {
      name = "nested";
      body =
        "sum : N.Nat → N.Nat\n\
         sum N.zero = 0\n\
         sum (N.suc k) = N._+_ (N.suc k) (sum k)\n\
         main : N.Nat → N.Nat\n\
         main N.zero = 0\n\
         main (N.suc n) = N._+_ (sum n) (N.suc (main n))\n";
      reference =
        (fun n ->
          let total = ref 0 in
          for k = 0 to n - 1 do
            total := !total + triangle k + 1
          done;
          !total);
      input = (fun i -> i mod 91);
    };
    {
      name = "digit_sum";
      body =
        "digits : N.Nat → N.Nat\n\
         digits N.zero = 0\n\
         digits (N.suc k) = N._+_ (N.mod-helper 0 9 k 9) (digits k)\n\
         main : N.Nat → N.Nat\n\
         main n = digits n\n";
      reference = (fun n -> (45 * (n / 10)) + (n mod 10 * ((n mod 10) - 1) / 2));
      input = Fun.id;
    };
    {
      name = "runtime_division";
      body =
        "f : N.Nat → N.Nat → N.Nat\n\
         f d n = N._+_ (N._*_ (N.div-helper 0 d n d) 100) (N.mod-helper 0 d n d)\n\
         main : N.Nat → N.Nat\n\
         main n = f (N.mod-helper 0 9 n 9) n\n";
      reference =
        (fun n ->
          let d = (n mod 10) + 1 in
          (n / d * 100) + (n mod d));
      input = (fun i -> i * 1_000_003);
    };
  ]

let count = 4096

let prepare program =
  match
    Check.run ~path:"sample.agda" (Source.of_string (header ^ program.body))
  with
  | Error d -> failwith (program.name ^ ": " ^ d.message)
  | Ok checked ->
      let entry = Check.Hir.global_count checked - 1 in
      let inputs = Array.init count program.input in
      let expected = Array.map program.reference inputs in
      (checked, entry, inputs, expected)

let run program code inputs expected =
  match Nat_jit.batch code inputs with
  | Ok results when results = expected -> ()
  | Ok _ -> failwith (program.name ^ ": wrong batch")
  | Error _ -> failwith (program.name ^ ": failed batch")

let median samples =
  let sorted = List.sort Float.compare samples in
  List.nth sorted (List.length sorted / 2)

let batches = 8

(* The CPU times that the rounds take on one backend, and its body size. *)
type samples = {
  mutable prepare : float list;
  mutable batch : float list;
  mutable body_bytes : int;
}

let timed action =
  let start = Sys.time () in
  let result = action () in
  (Sys.time () -. start, result)

(* Prepare the program once and run its batches on one backend. *)
let sample samples ~native program (checked, entry, inputs, expected) =
  let elapsed, code =
    timed (fun () ->
        Result.get_ok (Nat_jit.prepare ~front_end ~native checked ~entry))
  in
  samples.prepare <- elapsed :: samples.prepare;
  samples.body_bytes <- Nat_jit.code_size code;
  run program code inputs expected;
  let elapsed, () =
    timed (fun () ->
        for _ = 1 to batches do
          run program code inputs expected
        done)
  in
  samples.batch <- elapsed :: samples.batch

let report program backend samples ~object_bytes =
  let prepare_s = median samples.prepare in
  let batch_s = median samples.batch /. float_of_int batches in
  Printf.printf "%s,%s,%.1f,%.1f,%.2f,%d,%d\n%!" program.name backend
    (prepare_s *. 1e6) (batch_s *. 1e6)
    (batch_s *. 1e9 /. float_of_int count)
    samples.body_bytes object_bytes

let measure_program ~rounds program =
  let ((checked, entry, _, _) as prepared) = prepare program in
  let object_bytes =
    match
      Lower_unary.object_code ~front_end ~max_bytes:max_int checked ~entry
    with
    | Ok bytes -> String.length bytes
    | Error _ -> failwith (program.name ^ ": no object")
  in
  let samples () = { prepare = []; batch = []; body_bytes = 0 } in
  let native = samples () and portable = samples () in
  let sample_native () = sample native ~native:true program prepared in
  let sample_portable () = sample portable ~native:false program prepared in
  for round = 1 to rounds do
    if round mod 2 = 0 then (
      sample_native ();
      sample_portable ())
    else (
      sample_portable ();
      sample_native ())
  done;
  report program "default" native ~object_bytes;
  report program "portable" portable ~object_bytes

(* Alternate the backends within each round. Report the median CPU time
   of one preparation and of one batch, with the generated body size and the
   size of the equivalent host object. *)
let measure rounds =
  print_endline
    "program,backend,prepare_us,batch_us,ns_per_input,body_bytes,object_bytes";
  List.iter (measure_program ~rounds) programs

(* Print one line per program with the largest expected result, after
   comparing both backends with the reference. *)
let check () =
  List.iter
    (fun program ->
      let checked, entry, inputs, expected = prepare program in
      List.iter
        (fun native ->
          run program
            (Result.get_ok (Nat_jit.prepare ~front_end ~native checked ~entry))
            inputs expected)
        [ false; true ];
      Printf.printf "%s,%d\n" program.name (Array.fold_left max 0 expected))
    programs

(* A process counter can measure setup alone or setup plus N checked batches.
   Neither experiment requests an object or runs the comparison backend. *)
let work name batches =
  if batches < 0 || batches > 1024 then invalid_arg "expected 0 to 1024 batches";
  let selected =
    List.filter (fun p -> name = "all" || p.name = name) programs
  in
  if selected = [] then invalid_arg "unknown natural program";
  List.iter
    (fun program ->
      let checked, entry, inputs, expected = prepare program in
      let code = Result.get_ok (Nat_jit.prepare ~front_end checked ~entry) in
      for _ = 1 to batches do
        run program code inputs expected
      done;
      Printf.printf "%s,%d,%d\n" program.name batches
        (Array.fold_left max 0 expected))
    selected

let () =
  match List.tl (Array.to_list Sys.argv) with
  | [ "--check" ] -> check ()
  | [ "--work"; name; batches ] -> work name (int_of_string batches)
  | [] -> measure 15
  | [ "--rounds"; n ] -> measure (int_of_string n)
  | _ ->
      invalid_arg
        "usage: natural [--check | --rounds N | --work PROGRAM BATCHES]"
