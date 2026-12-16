(* Only replay leaves whose free variables all refer to the supplied
   slice and which cannot capture the surrounding binding cells. *)
type action = Drop | Replay of Term.term
type input = { meta : int; code : Term.term; action : action }

type plan = {
  source : Term.term;
  a : input;
  b : input;
  c : input;
  d : input;
  width : int;
}

type event = Bypass | Cold | Prepared | Rejected | Skipped | Invalidated | Hit

type entry =
  | Empty
  | Seen of Term.term
  | Declined of Term.term * int
  | Hot of plan

type t = entry array

let max_width = 32
let slots = 32
let create () = Array.make slots Empty

(* Other arguments of the same projection can have very different
   solutions. Index by the last meta, then check the entire source. *)
let rec slice n = function
  | Term.App (fn, Term.Var i) when i = n && n < max_width -> slice (n + 1) fn
  | Term.Meta id when id >= 0 && n >= 2 -> #(id, n)
  | _ -> #(-1, 0)

exception Unsupported

let action n code =
  let inside i = i >= 0 && i < n in
  match Eval.applied_leaf code (n - 1) with
  | This
      ( Term.Var i
      | Term.Sort (Term.Universe (Term.Var i))
      | Term.Pi (_, Term.Var i, _) )
    when inside i ->
      Drop
  | This (Term.Lam _ | Term.Lit _ | Term.Con _) -> Drop
  | This
      (( Term.App (Term.Var i, Term.Var j)
       | Term.App (Term.App (Term.Def _, Term.Var i), Term.Var j) ) as leaf)
    when inside i && inside j ->
      Replay leaf
  | This
      ((Term.Proj (Term.Var i, _, _) | Term.App (Term.Def _, Term.Var i)) as
       leaf)
    when inside i ->
      Replay leaf
  | _ -> raise Unsupported

let prepare_input (st : Term.t) meta n =
  if meta < 0 || meta >= st.meta_count then raise Unsupported;
  match st.metas.(meta).solution with
  | Some (Term.VLam (_, c)) ->
      let code = c.body in
      { meta; code; action = action n code }
  | _ -> raise Unsupported

let prepare st source a b c last nd =
  let #(ma, na) = slice 0 a in
  let #(mb, nb) = slice 0 b in
  let #(mc, nc) = slice 0 c in
  let a = prepare_input st ma na in
  let b = prepare_input st mb nb in
  let c = prepare_input st mc nc in
  let d = prepare_input st last nd in
  let width = max (max na nb) (max nc nd) in
  { source; a; b; c; d; width }

(* Captures may differ. All reads are inside the checked prefix. *)
let[@inline] matches (st : Term.t) input =
  input.meta < st.meta_count
  &&
  match st.metas.(input.meta).solution with
  | Some (Term.VLam (_, c)) -> c.body == input.code
  | _ -> false

let rec ready n env =
  n = 0
  ||
  match env with
  | op :: tail when Eval.peek_operand op <> Null -> ready (n - 1) tail
  | _ -> false

let[@inline] execute (st : Term.t) env input =
  match input.action with
  | Drop -> ()
  | Replay leaf ->
      Term.enter st;
      ignore (Eval.eval st env leaf);
      st.depth <- st.depth - 1

(* [record] is already evaluated. Hidden inputs are next, right to left.
   Every skipped body is a pure, zero-step construction. A replay or the
   final field entry reaches the same depth check before any later work. *)
let run plan (st : Term.t) env record field projection =
  execute st env plan.d;
  execute st env plan.c;
  execute st env plan.b;
  execute st env plan.a;
  Term.enter st;
  Term.tick st;
  let result = Eval.project st record field projection in
  st.depth <- st.depth - 1;
  result

let dispatch t (st : Term.t) ~env ~head ~record =
  match Term.spine4 head with
  | Term.Applied4 (Term.Def id, a, b, c, d) when id >= 0 && id < st.global_count
    -> (
      let g = st.globals.(id) in
      match (g.call_plan, g.definition, st.evaluation) with
      | ( Term.Field_call p,
          Term.Function { tree = Some (Term.Bind tree); builtin = None; _ },
          Term.Families { mode = Term.Native; _ } )
        when p.remaining_binders = 4 && p.after_first == tree
             && st.operand_capture = None && st.demand_depth = 0
             && st.call_inference = Term.Unique
             && not (Eval.rewriting_active st) -> (
          let #(last, nd) = slice 0 d in
          if last < 0 then #(Null, Bypass)
          else
            let key = last land (slots - 1) in
            match t.(key) with
            | Hot plan when plan.source == head ->
                if
                  matches st plan.a && matches st plan.b && matches st plan.c
                  && matches st plan.d && ready plan.width env
                then #(This (run plan st env record p.field p.projection), Hit)
                else (
                  t.(key) <- Seen head;
                  #(Null, Invalidated))
            | Declined (old, stamp) when old == head && stamp = st.solved ->
                #(Null, Skipped)
            | Seen old when old == head -> (
                match prepare st head a b c last nd with
                | plan ->
                    t.(key) <- Hot plan;
                    #(Null, Prepared)
                | exception Unsupported ->
                    t.(key) <- Declined (head, st.solved);
                    #(Null, Rejected))
            | _ ->
                t.(key) <- Seen head;
                #(Null, Cold))
      | _ -> #(Null, Bypass))
  | _ -> #(Null, Bypass)
