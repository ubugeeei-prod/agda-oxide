let source =
  Source.of_string
    {|module sample where
import Agda.Builtin.Nat as N

score : N.Nat → N.Nat → N.Nat
score x N.zero = N._*_ x x
score x (N.suc y) = N._+_ x (N._*_ 3 y)

main : N.Nat → N.Nat
main n = score (N.suc n) (N._-_ n 2047)
|}

let expected n = if n < 2048 then (n + 1) * (n + 1) else n + 1 + (3 * (n - 2048))

let check () =
  match Check.run ~path:"sample.agda" source with
  | Ok checked -> checked
  | Error d -> failwith d.message

let scalar () =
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

let batches () =
  print_endline "native,reuse,batch,seconds,ocaml_bytes";
  let checked = check () in
  let entry = Check.Hir.global_count checked - 1 in
  let inputs = Array.init 4096 Fun.id in
  let expected = Array.map expected inputs in
  let prepare native =
    Result.get_ok
      (Nat_jit.prepare ~front_end:Nat_erased.front_end ~native checked ~entry)
  in
  let run native reuse bulk =
    let prepared = prepare native in
    if native && Nat_jit.code_size prepared = 0 then failwith "no native code";
    let rounds = if reuse then 128 else 64 in
    Gc.full_major ();
    let initial = Gc.allocated_bytes () in
    let time = Sys.time () in
    for _ = 1 to rounds do
      let code = if reuse then prepared else prepare native in
      let output =
        if bulk then Result.get_ok (Nat_jit.batch code inputs)
        else Array.map (fun i -> Result.get_ok (Nat_jit.call code i)) inputs
      in
      if output <> expected then failwith "wrong values"
    done;
    let elapsed = Sys.time () -. time in
    Printf.printf "%b,%b,%b,%.6f,%.0f\n%!" native reuse bulk elapsed
      (Gc.allocated_bytes () -. initial)
  in
  for i = 1 to 5 do
    List.iter
      (fun native ->
        List.iter
          (fun reuse ->
            run native reuse (i mod 2 = 0);
            run native reuse (i mod 2 = 1))
          [ false; true ])
      [ false; true ]
  done

let () =
  match Array.to_list Sys.argv with
  | [ _ ] -> scalar ()
  | [ _; "--batch" ] -> batches ()
  | _ -> invalid_arg "usage: natural_cases [--batch]"
