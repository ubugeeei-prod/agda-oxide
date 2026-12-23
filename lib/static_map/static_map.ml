type 'a slot = Empty | Entry of { key : string; found : 'a option }

type 'a t = {
  count : int;
  longest : int;
  seed : int;
  slot_shift : int;
  buckets : int iarray;
  slots : 'a slot iarray;
}

type error =
  | Duplicate of string
  | Too_many_keys
  | Key_too_long
  | Too_many_key_bytes
  | Search_exhausted

let[@zero_alloc strict] length table = table.count

let[@inline always] bucket_index fingerprint mask =
  let mixed = fingerprint lxor (fingerprint lsr (Sys.int_size / 2)) in
  mixed land mask

let[@inline always] slot_index fingerprint displacement shift =
  (* The upper bits incorporate the low bits of the word during multiplication. *)
  Hash.int ~seed:displacement fingerprint lsr shift

external load64 : (string[@local_opt]) -> int -> (int64[@local_opt]) @@ portable
  = "%caml_string_get64u"

external get : ('a iarray[@local_opt]) -> int -> ('a[@local_opt]) @@ portable
  = "%array_unsafe_get"

let[@zero_alloc strict] equal_key (source @ local) start length (key @ local) =
  if length <> String.length key then false
  else
    let mutable offset = 0 in
    while
      offset <= length - 8 && load64 source (start + offset) = load64 key offset
    do
      offset <- offset + 8
    done;
    if offset <= length - 8 then false
    else (
      while
        offset < length
        && String.unsafe_get source (start + offset)
           = String.unsafe_get key offset
      do
        offset <- offset + 1
      done;
      offset = length)

let[@zero_alloc strict] find_slice table (source @ local) ~start ~length =
  if
    length < 0 || length > table.longest || start < 0
    || start > String.length source - length
  then None
  else
    let fingerprint = Hash.slice ~seed:table.seed source ~start ~length in
    let bucket = bucket_index fingerprint (Iarray.length table.buckets - 1) in
    let displacement = get table.buckets bucket in
    if displacement = -1 then None
    else
      (* Singleton buckets encode their already assigned slot directly. *)
      let slot =
        if displacement < -1 then -2 - displacement
        else slot_index fingerprint displacement table.slot_shift
      in
      match get table.slots slot with
      | Entry { key; found } when equal_key source start length key -> found
      | _ -> None

let[@zero_alloc strict] find table (key @ local) =
  find_slice table key ~start:0 ~length:(String.length key)

let[@zero_alloc strict] mem_slice table (source @ local) ~start ~length =
  Option.is_some (find_slice table source ~start ~length)

let[@zero_alloc strict] mem table (key @ local) =
  Option.is_some (find table key)

let max_keys = 32_768
let max_key_bytes = 4096
let max_total_bytes = 1024 * 1024
let probe_limit = 1_048_576
let seed_limit = 8
let displacement_limit = 128

exception Build_error of error
exception Retry

external seal : 'a array -> 'a iarray @@ portable = "%array_to_iarray"

let index_bits size =
  let rec round bits width =
    if width >= size then bits else round (bits + 1) (width * 2)
  in
  round 0 1

let layout entries longest max_probes =
  let count = Array.length entries in
  let buckets = Array.make (1 lsl index_bits ((count + 1) / 2)) (-1) in
  let slot_bits = index_bits (count + (count / 4)) in
  let slots = Array.make (1 lsl slot_bits) Empty in
  let bucket_mask = Array.length buckets - 1 in
  let slot_shift = Sys.int_size - slot_bits in
  let heads = Array.make (Array.length buckets) (-1) in
  let sizes = Array.make (Array.length buckets) 0 in
  let order = Array.init (Array.length buckets) Fun.id in
  let links = Array.make count (-1) in
  let fingerprints = Array.make count 0 in
  let proposed = Array.make count 0 in
  let marks = Array.make (Array.length slots) 0 in
  let probes = ref max_probes in
  let serial = ref 0 in
  (* Chain the keys of each bucket and count them. *)
  let distribute seed =
    Array.iteri
      (fun index -> function
        | Empty -> assert false
        | Entry { key; _ } ->
            let fingerprint =
              Hash.slice ~seed key ~start:0 ~length:(String.length key)
            in
            let bucket = bucket_index fingerprint bucket_mask in
            fingerprints.(index) <- fingerprint;
            links.(index) <- heads.(bucket);
            heads.(bucket) <- index;
            sizes.(bucket) <- sizes.(bucket) + 1)
      entries
  in
  (* Give a bucket the first displacement that sends all its keys to different
     vacant slots. *)
  let place_group bucket =
    let head = heads.(bucket) in
    let rec fits displacement index =
      if index = -1 then true
      else (
        if !probes = 0 then raise_notrace (Build_error Search_exhausted);
        decr probes;
        let slot = slot_index fingerprints.(index) displacement slot_shift in
        if marks.(slot) = !serial || slots.(slot) <> Empty then false
        else (
          marks.(slot) <- !serial;
          proposed.(index) <- slot;
          fits displacement links.(index)))
    in
    let rec seek displacement =
      if displacement = displacement_limit then raise_notrace Retry;
      incr serial;
      if fits displacement head then displacement else seek (displacement + 1)
    in
    buckets.(bucket) <- seek 0;
    let rec commit index =
      if index <> -1 then (
        slots.(proposed.(index)) <- entries.(index);
        commit links.(index))
    in
    commit head
  in
  let place seed =
    Array.fill heads 0 (Array.length heads) (-1);
    Array.fill sizes 0 (Array.length sizes) 0;
    Array.fill buckets 0 (Array.length buckets) (-1);
    Array.fill slots 0 (Array.length slots) Empty;
    distribute seed;
    (* The largest buckets go first, while most slots are vacant. *)
    Array.sort
      (fun left right ->
        let rank = Int.compare sizes.(right) sizes.(left) in
        if rank = 0 then Int.compare left right else rank)
      order;
    let next_empty = ref 0 in
    let place_single bucket =
      while slots.(!next_empty) <> Empty do
        incr next_empty
      done;
      let slot = !next_empty in
      slots.(slot) <- entries.(heads.(bucket));
      buckets.(bucket) <- -2 - slot;
      next_empty := slot + 1
    in
    Array.iter
      (fun bucket ->
        match sizes.(bucket) with
        | 0 -> ()
        | 1 -> place_single bucket
        | _ -> place_group bucket)
      order
  in
  let rec try_seed attempt =
    if attempt = seed_limit then raise_notrace (Build_error Search_exhausted);
    let seed = Hash.int ~seed:0 (attempt + 1) in
    match place seed with
    | () -> seed
    | exception Retry -> try_seed (attempt + 1)
  in
  let seed = try_seed 0 in
  (* Both arrays are owned by this build. No writer survives publication. *)
  {
    count;
    longest;
    seed;
    slot_shift;
    buckets = seal buckets;
    slots = seal slots;
  }

let check_probe_limit max_probes =
  if max_probes < 0 || max_probes > probe_limit then
    invalid_arg "Static_map.build: invalid placement-probe limit"

let build ?(max_probes = probe_limit) pairs =
  check_probe_limit max_probes;
  if Array.length pairs > max_keys then Error Too_many_keys
  else
    try
      let sorted = Array.copy pairs in
      let longest = ref (-1) in
      let total = ref 0 in
      Array.iter
        (fun (key, _) ->
          let length = String.length key in
          if length > max_key_bytes then
            raise_notrace (Build_error Key_too_long);
          if length > max_total_bytes - !total then
            raise_notrace (Build_error Too_many_key_bytes);
          total := !total + length;
          longest := max !longest length)
        sorted;
      Array.sort (fun (left, _) (right, _) -> String.compare left right) sorted;
      for index = 1 to Array.length sorted - 1 do
        let key, _ = sorted.(index) in
        if String.equal key (fst sorted.(index - 1)) then
          raise_notrace (Build_error (Duplicate key))
      done;
      let entries =
        Array.map (fun (key, found) -> Entry { key; found = Some found }) sorted
      in
      Ok (layout entries !longest max_probes)
    with Build_error error -> Error error

let build_set ?(max_probes = probe_limit) keys =
  check_probe_limit max_probes;
  if Array.length keys > max_keys then Error Too_many_keys
  else build ~max_probes (Array.map (fun key -> (key, ())) keys)
