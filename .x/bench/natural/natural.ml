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

(* Alternate the backends within each round. Report the median CPU time
   of one preparation and of one batch, with the native body size and the
   size of the equivalent host object. *)
let measure rounds =
  print_endline
    "program,backend,prepare_us,batch_us,ns_per_input,body_bytes,object_bytes";
  List.iter
    (fun program ->
      let checked, entry, inputs, expected = prepare program in
      let object_bytes =
        match
          Nat_jit.object_code ~front_end ~max_bytes:max_int checked ~entry
        with
        | Ok bytes -> String.length bytes
        | Error _ -> failwith (program.name ^ ": no object")
      in
      let timings = Hashtbl.create 4 in
      let time key f =
        let start = Sys.time () in
        let result = f () in
        let elapsed = Sys.time () -. start in
        Hashtbl.replace timings key
          (elapsed :: Option.value ~default:[] (Hashtbl.find_opt timings key));
        result
      in
      let sizes = Hashtbl.create 2 in
      for round = 1 to rounds do
        List.iter
          (fun native ->
            let code =
              time (native, `Prepare) (fun () ->
                  Result.get_ok
                    (Nat_jit.prepare ~front_end ~native checked ~entry))
            in
            Hashtbl.replace sizes native (Nat_jit.code_size code);
            run program code inputs expected;
            time (native, `Batch) (fun () ->
                for _ = 1 to 8 do
                  run program code inputs expected
                done))
          (if round mod 2 = 0 then [ true; false ] else [ false; true ])
      done;
      List.iter
        (fun native ->
          let prepare_s = median (Hashtbl.find timings (native, `Prepare)) in
          let batch_s = median (Hashtbl.find timings (native, `Batch)) /. 8. in
          Printf.printf "%s,%s,%.1f,%.1f,%.2f,%d,%d\n%!" program.name
            (if native then "native" else "portable")
            (prepare_s *. 1e6) (batch_s *. 1e6)
            (batch_s *. 1e9 /. float_of_int count)
            (Hashtbl.find sizes native)
            object_bytes)
        [ true; false ])
    programs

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

let () =
  match List.tl (Array.to_list Sys.argv) with
  | [ "--check" ] -> check ()
  | [] -> measure 15
  | [ "--rounds"; n ] -> measure (int_of_string n)
  | _ -> invalid_arg "usage: natural [--check | --rounds N]"
