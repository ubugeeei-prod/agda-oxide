(* Isolate accounting from the cost or saving of a guarded read. A full
   rotation in each lane visits every position in the periodic input. *)
module R = Eval_jit.Residual
module S = Eval_jit.Residual_sample

let price =
  Option.get (R.price ~width:1024 ~saving_per_hit:5 ~extra_per_miss:1 ~setup:32)

let size = 1 lsl 21
let repetitions = 16

let run stride hits =
  let t = Option.get (S.create ~stride ~seed:0) in
  for i = 0 to size - 1 do
    let k = S.enter t ~first:(i land 32767 = 0) in
    if S.due k && i land 7 < hits then S.credit t k
  done;
  let r = S.review price t in
  let count = size / 8 * hits in
  let net =
    match r.advice with
    | Try offer -> offer.net
    | Withhold -> 0
    | Undecided -> failwith "incomplete recording"
  in
  if
    r.reached <> size
    || r.starts <> size / 32768
    || r.probes <> size / stride
    || r.credited <> count / stride
    || r.low <> count || r.high <> count
    || net <> max 0 ((6 * count) - size - (32 * r.starts))
  then failwith "wrong sample or offer";
  net

let () =
  let stride = int_of_string Sys.argv.(1) in
  let before = Gc.allocated_bytes () in
  let total = ref 0 in
  for i = 0 to repetitions - 1 do
    total := !total + run stride (1 + (i land 1))
  done;
  let allocated = Gc.allocated_bytes () -. before in
  Printf.printf "%d,%d,%d,%d,%.0f\n" stride (size * repetitions)
    (size * repetitions / stride)
    !total allocated
