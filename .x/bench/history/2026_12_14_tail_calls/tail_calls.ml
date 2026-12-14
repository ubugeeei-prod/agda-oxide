let source =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat → N.Nat
sum a N.zero = a
sum a (N.suc n) = sum (N._+_ a (N.suc n)) n

main : N.Nat → N.Nat
main n = sum 0 n
|}

let offset call =
  Source.of_string
    ({|module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat → N.Nat
sum a N.zero = a
sum a (N.suc n) = sum (N._+_ a (N.suc n)) n

main : N.Nat → N.Nat
main n = |}
   ^ call ^ "\n")

let wrapped =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat → N.Nat
sum a N.zero = a
sum a (N.suc n) = sum (N._+_ a (N.suc n)) n

series : N.Nat → N.Nat
series k = sum 0 k

main : N.Nat → N.Nat
main n = N._+_ n (series (N._-_ n 1))
|}

let chain =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat → N.Nat
sum a N.zero = a
sum a (N.suc n) = sum (N._+_ a (N.suc n)) n

count : N.Nat → N.Nat
count N.zero = 0
count (N.suc k) = N.suc (count k)

main : N.Nat → N.Nat
main n = N._+_ (sum 0 (N._-_ n 1)) (count n)
|}

let recursive_seed =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat → N.Nat
sum a N.zero = a
sum a (N.suc n) = sum (N._+_ a (N.suc n)) n

add : N.Nat → N.Nat → N.Nat
add a N.zero = sum 0 a
add a (N.suc k) = N.suc (add a k)

main : N.Nat → N.Nat
main n = add (N._-_ n 1) n
|}

let nested =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

unit : N.Nat → N.Nat
unit N.zero = 0
unit (N.suc n) = 1

add : N.Nat → N.Nat → N.Nat
add a N.zero = a
add a (N.suc n) = add (N.suc a) n

main : N.Nat → N.Nat
main N.zero = 0
main (N.suc k) = N._+_ (add (main k) (unit k)) (N.suc (N._-_ k (unit k)))
|}

let guarded =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat → N.Nat
sum a N.zero = a
sum a (N.suc n) = sum (N._+_ a (N.suc n)) n

choose : N.Nat → N.Nat → N.Nat
choose n N.zero = sum 0 n
choose n (N.suc _) = N._+_ n (sum 0 (N._-_ n 1))

main : N.Nat → N.Nat
main n = choose n (N._-_ n 128)
|}

let partial =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat → N.Nat
sum a N.zero = a
sum a (N.suc n) = sum (N._+_ a (N.suc n)) n

main : N.Nat → N.Nat
main = sum 0
|}

let second_order =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

main : N.Nat → N.Nat
main N.zero = 0
main (N.suc N.zero) = 1
main (N.suc (N.suc k)) =
  N._+_ (main (N.suc k)) (N.suc (N._-_ (main (N.suc k)) (main k)))
|}

let single_answer step =
  Source.of_string
    ({|module sample where
import Agda.Builtin.Nat as N

main : N.Nat → N.Nat
main N.zero = 0
main (N.suc N.zero) = 1
main (N.suc (N.suc k)) = |}
   ^ step ^ "\n")

let primitive =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

main : N.Nat → N.Nat
main N.zero = 0
main (N.suc k) = N._+_ (N.suc k) (main k)
|}

let changing =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

series : N.Nat → N.Nat → N.Nat
series a N.zero = a
series a (N.suc k) = N._+_ a (series (N.suc a) k)

main : N.Nat → N.Nat
main n = series 0 n
|}

let strided =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

series : N.Nat → N.Nat → N.Nat
series a N.zero = a
series a (N.suc k) = N._+_ a (series (N._+_ a 3) k)

main : N.Nat → N.Nat
main n = series 0 n
|}

let runtime_stride =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

series : N.Nat → N.Nat → N.Nat → N.Nat
series a d N.zero = a
series a d (N.suc k) = N._+_ a (series (N._+_ a d) d k)

main : N.Nat → N.Nat
main n = series 0 n n
|}

let decreasing =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

series : N.Nat → N.Nat → N.Nat → N.Nat
series a d N.zero = a
series a d (N.suc k) = N._+_ a (series (N._-_ a d) d k)

main : N.Nat → N.Nat
main n = series (N._*_ n n) n n
|}

let fixed =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

series : N.Nat → N.Nat → N.Nat → N.Nat
series a N.zero b = b
series a (N.suc k) b = N._+_ (N._+_ a k) (series a k b)

main : N.Nat → N.Nat
main n = series 1 n 0
|}

let () =
  let source, args =
    match Array.to_list Sys.argv with
    | _ :: "--seed" :: args -> (offset "sum n (N._-_ n 1)", args)
    | _ :: "--resume" :: args -> (offset "N._+_ n (sum 0 (N._-_ n 1))", args)
    | _ :: "--chain" :: args -> (chain, args)
    | _ :: "--recursive-seed" :: args -> (recursive_seed, args)
    | _ :: "--nested" :: args -> (nested, args)
    | _ :: "--guarded" :: args -> (guarded, args)
    | _ :: "--wrapped" :: args -> (wrapped, args)
    | _ :: "--partial" :: args -> (partial, args)
    | _ :: "--second-order" :: args -> (second_order, args)
    | _ :: "--older" :: args ->
        (single_answer "N._+_ (N._+_ (N._+_ k k) 3) (main k)", args)
    | _ :: "--recent" :: args ->
        (single_answer "N._+_ (N._+_ k 2) (main (N.suc k))", args)
    | _ :: "--primitive" :: args -> (primitive, args)
    | _ :: "--decreasing" :: args -> (decreasing, args)
    | _ :: "--runtime-stride" :: args -> (runtime_stride, args)
    | _ :: "--strided" :: args -> (strided, args)
    | _ :: "--changing" :: args -> (changing, args)
    | _ :: "--fixed" :: args -> (fixed, args)
    | _ :: args -> (source, args)
    | [] -> invalid_arg "missing program name"
  in
  let checked =
    match Check.run ~path:"sample.agda" source with
    | Ok checked -> checked
    | Error d -> failwith d.message
  in
  let entry = Check.Hir.global_count checked - 1 in
  let prepare native =
    Result.get_ok
      (Nat_jit.prepare ~front_end:Nat_erased.front_end ~native checked ~entry)
  in
  let inputs = Array.init 4096 (fun i -> (i mod 256) + 1) in
  let stride n =
    if source == strided then 3
    else if source == runtime_stride || source == decreasing then n
    else 1
  in
  let expected = Array.map (fun n -> stride n * n * (n + 1) / 2) inputs in
  let run code =
    if Result.get_ok (Nat_jit.batch code inputs) <> expected then
      failwith "wrong batch"
  in
  let sample pair native fresh =
    let code = prepare native in
    let size = Nat_jit.code_size code in
    if native && size = 0 then failwith "native code unavailable";
    run code;
    Gc.full_major ();
    let before = Gc.allocated_bytes () in
    let start = Sys.time () in
    for _ = 1 to 4 do
      run (if fresh then prepare native else code)
    done;
    let elapsed = Sys.time () -. start in
    let bytes = Gc.allocated_bytes () -. before in
    Printf.printf "%d,%b,%b,%d,%.6f,%.0f\n%!" pair native fresh size elapsed
      bytes
  in
  match args with
  | [ "--check" ] ->
      let evaluate native =
        Result.get_ok (Nat_jit.batch (prepare native) inputs)
      in
      let portable = evaluate false and native = evaluate true in
      Array.iteri
        (fun i n ->
          if portable.(i) <> expected.(i) || native.(i) <> expected.(i) then
            failwith "wrong batch";
          Printf.printf "%d,%d\n" n expected.(i))
        inputs
  | [] ->
      print_endline "pair,native,fresh,body_bytes,seconds,ocaml_bytes";
      for pair = 1 to 5 do
        let first = pair mod 2 = 0 in
        List.iter
          (fun fresh ->
            sample pair first fresh;
            sample pair (not first) fresh)
          [ true; false ]
      done
  | _ ->
      invalid_arg
        "usage: tail_calls \
         [--primitive|--second-order|--older|--recent|--fixed|--changing|--strided|--runtime-stride|--decreasing|--partial|--seed|--resume|--wrapped|--chain|--recursive-seed|--nested|--guarded] \
         [--check]"
