(* Readback can share an application between several branches. Keep only
   completed visits within one walk. A bounded hash prefix picks a bucket,
   and only physical identity permits skipping a second visit. *)

let buckets = 512
let ways = 16

(* Probe consecutive applications so that siblings can reuse work.
   Over a mostly distinct tree, a lookup at every node costs more
   than the traversal itself. Outside each window, still walk both
   children. Only a completed physical match can skip a subtree.
   After a hit, keep probing until a whole window goes by without
   finding another shared application. *)
let window_size = 32
let period = 1024

type t = {
  mutable remaining : int;
  mutable window : int;
  mutable entries : Term.term array;
  mutable cursors : int array;
}

let create () =
  { remaining = 65_536; window = 0; entries = [||]; cursors = [||] }

let[@inline] visit core seen term ~hit (scan @ local) =
  if seen.remaining > 0 then (
    seen.remaining <- seen.remaining - 1;
    scan ())
  else (
    Term.tick core;
    seen.window <- seen.window + 1;
    if seen.window = window_size then (
      seen.window <- 0;
      seen.remaining <- period - window_size);
    if Array.length seen.entries = 0 then (
      seen.entries <- Array.make (buckets * ways) (Term.Var 0);
      seen.cursors <- Array.make buckets 0);
    let bucket = Hashtbl.hash term land (buckets - 1) in
    let base = ways * bucket in
    let rec visited i =
      i < ways && (seen.entries.(base + i) == term || visited (i + 1))
    in
    if visited 0 then (
      seen.remaining <- 0;
      seen.window <- 0;
      hit)
    else
      let result = scan () in
      let slot = seen.cursors.(bucket) in
      seen.entries.(base + slot) <- term;
      seen.cursors.(bucket) <- (slot + 1) land (ways - 1);
      result)
