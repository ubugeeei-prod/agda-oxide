(* Aggregate completed comparisons only. Nested intervals must not be added.
   Arguments are successive triples of minimum work, capture budget and log. *)
type range = {
  start : int;
  stop : int;
  kind : int;
  flags : int;
  direct : int;
  probes : int;
  winner : int;
}

let read minimum channel =
  let rows = ref [] and total = ref (-1) and first = ref (-1) in
  let ticks = Array.make 4 (-1) and stop = ref (-1) and recorded = ref (-1) in
  let number = int_of_string in
  let parse line =
    match String.split_on_char ' ' line with
    | [ "pair"; serial; a; b; k; _; _; _; _; f; d; s; w; _; _ ] ->
        let start = number a and stop = number b in
        if number serial <> !total + 1 || start < 0 || stop - start < minimum
        then failwith "invalid comparison interval";
        incr total;
        rows :=
          {
            start;
            stop;
            kind = number k;
            flags = number f;
            direct = number d;
            probes = number s;
            winner = number w;
          }
          :: !rows
    | "first" :: fuel :: _ ->
        if !first >= 0 then failwith "duplicate start";
        first := number fuel;
        total := 0
    | [ "totals"; n; _; _ ] -> recorded := number n
    | [ "mode"; k; _; n ] -> ticks.(number k) <- number n
    | [ "stop"; _; _; _; _; fuel; _ ] -> stop := number fuel
    | _ -> ()
  in
  let rec loop n =
    match input_line channel with
    | exception End_of_file -> ()
    | _ when n >= 400_000 -> failwith "oversized trace"
    | line ->
        parse line;
        loop (n + 1)
  in
  loop 0;
  let duration = !first - !stop in
  if
    !stop < 0 || duration <= 0 || !recorded <> !total
    || Array.exists (fun x -> x < 0) ticks
    || Array.fold_left ( + ) 0 ticks <> duration
    || List.exists (fun r -> r.stop > duration) !rows
  then failwith "incomplete interval";
  let order x y =
    let d = Int.compare x.start y.start in
    if d = 0 then Int.compare y.stop x.stop else d
  in
  List.sort order !rows

let report minimum budget name rows =
  let select label predicate =
    let rec next count outermost finish covered largest = function
      | [] ->
          Printf.printf "%d,%d,%s,%s,%d,%d,%d,%d\n" minimum budget name label
            count outermost covered largest
      | r :: rest when not (predicate r) ->
          next count outermost finish covered largest rest
      | r :: rest when r.stop <= finish ->
          next (count + 1) outermost finish covered largest rest
      | r :: rest ->
          if r.start < finish then failwith "crossing calls";
          let duration = r.stop - r.start in
          next (count + 1) (outermost + 1) r.stop (covered + duration)
            (max largest duration) rest
    in
    next 0 0 0 0 0 rows
  in
  let has bit r = r.flags land bit <> 0 in
  select "all" (fun _ -> true);
  select "bucket" (has 1);
  select "pair" (has 2);
  select "context" (has 4);
  select "depth" (has 8);
  select "owner" (has 16);
  select "identity" (has 32);
  select "reflexive" (fun r -> r.direct >= 0);
  let sum f = List.fold_left (fun a r -> a + f r) 0 rows in
  Printf.eprintf "%d %d %s probes %d direct %d winner %d\n" minimum budget name
    (sum (fun r -> r.probes))
    (sum (fun r -> abs r.direct))
    (sum (fun r -> max r.winner 0))

let () =
  if Array.length Sys.argv < 4 || (Array.length Sys.argv - 1) mod 3 <> 0 then
    failwith "expected triples of minimum, budget and log";
  print_endline
    "minimum,budget,mode,filter,count,outermost,covered_steps,largest_steps";
  for i = 0 to ((Array.length Sys.argv - 1) / 3) - 1 do
    let minimum = int_of_string Sys.argv.((3 * i) + 1) in
    let budget = int_of_string Sys.argv.((3 * i) + 2) in
    let rows =
      In_channel.with_open_text Sys.argv.((3 * i) + 3) (read minimum)
    in
    report minimum budget "inspect" (List.filter (fun r -> r.kind = 2) rows);
    report minimum budget "solve" (List.filter (fun r -> r.kind = 3) rows)
  done
