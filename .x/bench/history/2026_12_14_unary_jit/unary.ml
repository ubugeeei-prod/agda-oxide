let source =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

triangle : N.Nat → N.Nat
triangle n = N._*_ n (N.suc n)

cost : N.Nat → N.Nat → N.Nat
cost x y = N._+_ (N._*_ 3 x) (N._*_ 2 y)

main : N.Nat → N.Nat
main n = N._-_ (cost (triangle n) (N.suc n)) 7
|}

let check () =
  match Check.run ~path:"sample.agda" source with
  | Ok checked -> checked
  | Error d -> failwith d.message

let expected i = max 0 ((3 * i * (i + 1)) + (2 * (i + 1)) - 7)

let () =
  let checked = check () in
  let entry = Check.Hir.global_count checked - 1 in
  let prepare native =
    Result.get_ok
      (Nat_jit.prepare ~front_end:Nat_erased.front_end ~native checked ~entry)
  in
  let test native =
    let code = prepare native in
    if native && Nat_jit.code_size code = 0 then
      failwith "native code unavailable";
    for i = 0 to 4095 do
      if Nat_jit.call code i <> Ok (expected i) then failwith "wrong value"
    done;
    if Result.is_ok (Nat_jit.call code max_int) then failwith "missed overflow"
  in
  test true;
  test false;
  Printf.printf
    "pair,native,scope,iterations,inputs,body_bytes,seconds,ocaml_bytes,checksum\n";
  let measure pair native scope iterations inputs =
    let prepared = prepare native in
    let result = ref 0 in
    Gc.full_major ();
    let bytes = Gc.allocated_bytes () in
    let start = Sys.time () in
    for _ = 1 to iterations do
      let code = if scope = "reuse" then prepared else prepare native in
      for i = 0 to inputs - 1 do
        result := !result + Result.get_ok (Nat_jit.call code i)
      done
    done;
    let elapsed = Sys.time () -. start in
    let allocated = Gc.allocated_bytes () -. bytes in
    let sum = ref 0 in
    for i = 0 to inputs - 1 do
      sum := !sum + expected i
    done;
    if !result <> iterations * !sum then failwith "wrong checksum";
    Printf.printf "%d,%b,%s,%d,%d,%d,%.6f,%.0f,%d\n%!" pair native scope
      iterations inputs
      (Nat_jit.code_size prepared)
      elapsed allocated !result
  in
  for pair = 1 to 5 do
    let alternate scope count n =
      measure pair (pair mod 2 = 0) scope count n;
      measure pair (pair mod 2 = 1) scope count n
    in
    alternate "prepare" 128 1;
    alternate "batch" 64 4096;
    alternate "reuse" 512 4096
  done
