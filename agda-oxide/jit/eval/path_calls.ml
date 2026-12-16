(* Only integer hints outlive an opening. Each use still needs a
   completed result from this very opening. *)
type entry = {
  callee : int;
  body : Term.term;
  env : Term.operand list;
  demand : int;
  value : Term.value;
  ticks : int;
  rise : int;
}

type projection = {
  cells : int;
  record : Term.value;
  projection : int;
  field : int;
  demand : int;
  value : Term.value;
  ticks : int;
  rise : int;
}

type t = {
  projectors : int array;
  balance : int array;
  projected : projection or_null array;
  selected : int array;
  recent : entry or_null array;
  mutable turn : int;
  mutable owner : Term.t or_null;
  mutable solved : int;
}

let projection_capacity = 16
let projection_fee = 3
let capacity = 32
let max_inputs = 32
let minimum_ticks = 2
let period = 128

let create () =
  {
    projectors = Array.make projection_capacity (-1);
    balance = Array.make projection_capacity 0;
    projected = Array.make projection_capacity Null;
    selected = Array.make capacity (-1);
    recent = Array.make capacity Null;
    turn = 0;
    owner = Null;
    solved = -1;
  }

let within t (st : Term.t) (open_path @ local) =
  if t.owner <> Null then invalid_arg "Path_calls.within";
  if t.turn = 0 then Array.fill t.selected 0 capacity (-1);
  if t.turn = 1 then Array.fill t.projectors 0 projection_capacity (-1);
  t.owner <- This st;
  t.solved <- st.solved;
  let release () =
    t.owner <- Null;
    Array.fill t.projected 0 projection_capacity Null;
    Array.fill t.recent 0 capacity Null
  in
  match open_path () with
  | value ->
      release ();
      t.turn <- (t.turn + 1) mod period;
      value
  | exception error ->
      release ();
      t.turn <- 0;
      raise error

let rec ready remaining = function
  | [] -> true
  | x :: xs ->
      remaining > 0 && Eval.peek_operand x <> Null && ready (remaining - 1) xs

let rec same remaining left right =
  match (left, right) with
  | [], [] -> true
  | x :: xs, y :: ys when remaining > 0 -> (
      match (Eval.peek_operand x, Eval.peek_operand y) with
      | This a, This b -> a == b && same (remaining - 1) xs ys
      | _ -> false)
  | _ -> false

let eligible t (st : Term.t) =
  t.owner == This st && t.solved = st.solved && st.operand_capture = None
  && st.call_inference = Term.Unique
  && (not st.scope.reading_line)
  && (not (Eval.rewriting_active st))
  &&
  match st.evaluation with
  | Term.Families { mode = Term.Native; _ } -> true
  | _ -> false

let considers_case t callee =
  t.turn = 0 || t.selected.(callee land (capacity - 1)) = callee

(* Adjacent fields often have consecutive numbers. Mix in the next four
   bits so families spaced a table length apart can coexist. *)
let field_index id = id lxor (id lsr 4) land (projection_capacity - 1)

let considers_projection t projection =
  let index = field_index projection in
  t.turn = 1
  || (t.turn <> 0 && t.projectors.(index) = projection && t.balance.(index) > 0)

let[@inline] replay (st : Term.t) value ticks rise =
  let peak = st.depth + rise in
  Term.charge st ticks;
  if peak > st.scope.depth_bound then st.scope.depth_bound <- peak lor 255;
  #(This value, peak)

let dispatch t (st : Term.t) ~callee ~body ~env ~(observe @ local) =
  let index = callee land (capacity - 1) in
  if
    (not (considers_case t callee))
    || callee < 0 || callee >= st.global_count
    || not (eligible t st)
  then #(Null, -1)
  else
    let depth = st.depth and demand = st.demand_depth in
    match t.recent.(index) with
    | This e
      when e.callee = callee && e.body == body && e.demand = demand
           && e.ticks <= st.fuel
           && e.rise <= st.max_depth - depth
           && same max_inputs e.env env ->
        if t.turn = 0 then t.selected.(index) <- callee;
        replay st e.value e.ticks e.rise
    | _ when ready max_inputs env ->
        let before = st.fuel in
        let #(value, peak) = observe () in
        let ticks = before - st.fuel in
        (* Applying a neutral head can build its spine entirely within
           the case-body tick. A variable read pays the same tick. *)
        if
          (ticks >= minimum_ticks
          || (ticks = 1 && match body with Term.App _ -> true | _ -> false))
          && peak >= depth && peak <= st.max_depth && st.depth = depth
          && st.demand_depth = demand && eligible t st
        then
          t.recent.(index) <-
            This
              { callee; body; env; demand; value; ticks; rise = peak - depth };
        #(This value, -1)
    | _ -> #(Null, -1)

(* Recovering the arguments of a copattern reverses the spine. Estimate
   this work from the ready application cells, excluding the body's fuel
   which [dispatch] may already cover. Refuse partial counts. *)
let rec spine_cells n = function
  | [] -> n
  | Term.EApp x :: tail when n < max_inputs && Eval.peek_operand x <> Null ->
      spine_cells (n + 1) tail
  | _ -> -1

(* Three list cells pay for one nine-word entry. Only sample the
   residual work after the first opening selected its case bodies. *)
let record_projection t index projection =
  if t.projectors.(index) <> projection then (
    t.balance.(index) <- 0;
    t.projectors.(index) <- projection);
  t.balance.(index) <- max (-256) (t.balance.(index) - projection_fee)

let project t (st : Term.t) ~projection ~field ~record ~(observe @ local) =
  let index = field_index projection in
  let sampling = t.turn = 1 in
  if
    (not (considers_projection t projection))
    || projection < 0
    || projection >= st.global_count
    || field < 0
    || not (eligible t st)
  then #(Null, -1)
  else
    match record with
    | Term.VBlocked (_, spine, blocker) when blocker = Term.rigid -> (
        let depth = st.depth and demand = st.demand_depth in
        match t.projected.(index) with
        | This e
          when e.record == record && e.projection = projection
               && e.field = field && e.demand = demand && e.ticks <= st.fuel
               && e.rise <= st.max_depth - depth ->
            if sampling then
              t.balance.(index) <- min 256 (t.balance.(index) + e.cells);
            replay st e.value e.ticks e.rise
        | _ ->
            let cells = spine_cells 0 spine in
            if cells <= 0 then #(Null, -1)
            else
              let before = st.fuel in
              let #(value, peak) = observe () in
              let ticks = before - st.fuel in
              if
                ticks > 0 && peak >= depth && peak <= st.max_depth
                && st.depth = depth && st.demand_depth = demand && eligible t st
              then (
                if sampling then record_projection t index projection;
                t.projected.(index) <-
                  This
                    {
                      cells;
                      record;
                      projection;
                      field;
                      demand;
                      value;
                      ticks;
                      rise = peak - depth;
                    });
              #(This value, -1))
    | _ -> #(Null, -1)
