(* Every four dispatches include a miss, a direct saving and two
   failed attempts. The initial miss starts every slot in each phase.
   The last output row is the group's own recording. *)
module A = Eval_jit.Admission
module R = Eval_jit.Residual
module S = Eval_jit.Residual_sample
module G = S.Shared

let size = 1 lsl 18

let policy =
  Option.get (R.price ~width:1024 ~saving_per_hit:5 ~extra_per_miss:1 ~setup:32)

let route slots ordered i =
  let slot = (((i lsr 2) * 13) + (i lsr 7)) mod slots in
  let hit = i land 3 = 1 in
  let last = if hit && ordered then slot else slots - 1 in
  #(i land 4095 = 0, slot, hit, last)

let separate slots ordered =
  let clocks =
    Array.init (slots + 1) (fun _ -> Option.get (S.create ~stride:256 ~seed:0))
  in
  for i = 0 to size - 1 do
    let #(first, slot, hit, last) = route slots ordered i in
    let group = S.enter clocks.(slots) ~first in
    if hit && S.due group then S.credit clocks.(slots) group;
    for j = 0 to last do
      let stream = clocks.(j) in
      let ticket = S.enter stream ~first in
      if j = slot && hit && S.due ticket then S.credit stream ticket
    done
  done;
  Array.map (S.review policy) clocks

let shared slots ordered =
  let t = Option.get (G.create ~slots ~stride:256 ~seed:0) in
  for i = 0 to size - 1 do
    let #(first, slot, hit, last) = route slots ordered i in
    if i land 3 = 0 then G.skip t ~first
    else
      let k = G.enter t ~first ~slot in
      if hit then G.finish k ~last
  done;
  Array.init (slots + 1) (fun slot ->
      if slot = slots then G.review_group policy t else G.review policy t ~slot)

let () =
  let slots = int_of_string Sys.argv.(1) in
  if slots < 1 || slots > A.max_sites then invalid_arg "slot count";
  let ordered =
    match Sys.argv.(2) with
    | "ordered" -> true
    | "common" -> false
    | _ -> invalid_arg "population"
  in
  let run =
    match Sys.argv.(3) with
    | "shared" -> shared
    | "separate" -> separate
    | _ -> invalid_arg "collector"
  in
  let before = Gc.allocated_bytes () in
  let reports = run slots ordered in
  let allocated = Gc.allocated_bytes () -. before in
  let work =
    Array.fold_left (fun total (r : S.report) -> total + r.reached) 0 reports
    - reports.(slots).reached
  in
  Printf.eprintf "accounting %d %d %.0f\n" size work allocated;
  Array.iteri
    (fun slot (r : S.report) ->
      let net =
        match r.advice with
        | Try offer -> offer.net
        | Withhold -> 0
        | Undecided -> -1
      in
      Printf.printf "%d,%d,%d,%d,%d,%d,%d,%d\n" slot r.starts r.reached r.probes
        r.credited r.low r.high net)
    reports
