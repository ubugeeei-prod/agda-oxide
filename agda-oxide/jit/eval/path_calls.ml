(* Keep only the callee numbers between path openings. A number earns
   a slot by repeating a completed call on a sampling pass. Each use
   still needs a current witness from this very opening. *)
type entry = {
  callee : int;
  body : Term.term;
  env : Term.operand list;
  demand : int;
  value : Term.value;
  ticks : int;
  rise : int;
}

type t = {
  selected : int array;
  recent : entry or_null array;
  mutable turn : int;
  mutable owner : Term.t or_null;
  mutable solved : int;
}

let capacity = 32
let max_inputs = 32
let minimum_ticks = 2
let period = 128

let create () =
  {
    selected = Array.make capacity (-1);
    recent = Array.make capacity Null;
    turn = 0;
    owner = Null;
    solved = -1;
  }

let within t (st : Term.t) (open_path @ local) =
  if t.owner <> Null then invalid_arg "Path_calls.within";
  if t.turn = 0 then Array.fill t.selected 0 capacity (-1);
  t.owner <- This st;
  t.solved <- st.solved;
  let release () =
    t.owner <- Null;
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

let dispatch t (st : Term.t) ~callee ~body ~env ~(observe @ local) =
  let index = callee land (capacity - 1) in
  if
    (t.turn <> 0 && t.selected.(index) <> callee)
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
        let peak = depth + e.rise in
        Term.charge st e.ticks;
        if peak > st.scope.depth_bound then st.scope.depth_bound <- peak lor 255;
        #(This e.value, peak)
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
