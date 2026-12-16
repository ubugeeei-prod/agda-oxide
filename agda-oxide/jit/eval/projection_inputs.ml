(* Only replay leaves whose free variables all refer to the supplied
   slice and which cannot capture the surrounding binding cells. *)
type action = Drop | Replay of Term.term
type input = { meta : int; code : Term.term; action : action }

(* Only group a whole parameter list. Every other position in the
   chosen schedule must already be a pure drop. *)
type group = Separate | Adjacent of int | Repeated_maximum of int * int * int

let group a b c d =
  match (a.action, b.action, c.action, d.action) with
  | ( Drop,
      Drop,
      Replay (Term.App (Term.Var i, Term.Var x)),
      Replay (Term.App (Term.Var j, Term.Var y)) )
    when i = j + 1 && x = y ->
      Adjacent j
  | ( Replay (Term.App (Term.App (Term.Def m, Term.Var i), Term.Var j)),
      Replay (Term.App (Term.App (Term.Def n, Term.Var k), Term.Var l)),
      Drop,
      Drop )
    when m = n && i = k && j = l ->
      Repeated_maximum (m, i, j)
  | _ -> Separate

type plan = {
  id : int;
  group : group;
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

(* An index suggests where to look in the current table. Do not retain
   the entry separately. A replacement or invalidation must take effect
   even when a projection calls the evaluator recursively. *)
type t = {
  entries : entry array;
  mutable recent : int;
  mutable previous : int;
  mutable bodies : bool;
}

let max_width = 32
let slots = 32

let create () =
  { entries = Array.make slots Empty; recent = 0; previous = 0; bodies = false }

(* Decide once per scope whether to offer the earlier entry. A replacement
   may leave the hint set. It cannot keep a plan alive or authorize a hit. *)
let[@zero_alloc] has_body_candidate t = t.bodies
let[@inline] candidate width slot = width >= 4 && slot > 0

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

let prepare st id source a b c last nd =
  let #(ma, na) = slice 0 a in
  let #(mb, nb) = slice 0 b in
  let #(mc, nc) = slice 0 c in
  let a = prepare_input st ma na in
  let b = prepare_input st mb nb in
  let c = prepare_input st mc nc in
  let d = prepare_input st last nd in
  let width = max (max na nb) (max nc nd) in
  { id; source; a; b; c; d; width; group = group a b c d }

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

(* The enclosing plan has checked both slots. A variable body still
   observes its current capture. Enter the lambda even when its fresh
   closure or argument will be discarded. *)
let[@inline] discard_call (st : Term.t) env i j =
  let arg = Eval.read_cell st env j in
  let fn = Eval.read_cell st env i in
  match fn with
  | Term.VLam (_, { body = Term.Var slot; env = captured })
    when slot >= 0 && slot <= max_width ->
      Term.enter st;
      if slot > 0 then ignore (Eval.read_cell st captured (slot - 1));
      st.depth <- st.depth - 1
  | Term.VLam (_, { body = Term.Lam _; _ }) ->
      Term.enter st;
      st.depth <- st.depth - 1
  | _ -> ignore (Eval.apply st fn arg)

let[@inline] primitive (st : Term.t) id expected =
  id >= 0 && id < st.global_count
  &&
  match st.globals.(id).definition with
  | Term.Primitive p -> p == expected
  | _ -> false

(* Rigid successors only allocate. A maximum can charge a comparison
   even for equal rigid identifiers. The shared guard also requires
   physical identity. Keep forcing and comparison on every miss. *)
let[@inline] discard (st : Term.t) env leaf =
  match leaf with
  | Term.App (Term.Var i, Term.Var j) -> discard_call st env i j
  | Term.App (Term.Def id, Term.Var i) when primitive st id Term.Level_suc -> (
      let level = Eval.read_cell st env i in
      match level with
      | Term.VRigid (_, []) -> ()
      | _ -> ignore (Eval.level_successor st level))
  | Term.App (Term.App (Term.Def id, Term.Var i), Term.Var j)
    when primitive st id Term.Level_max ->
      let right = Eval.read_cell st env j in
      let left = Eval.read_cell st env i in
      if not (Rigid_level.holds left right) then
        ignore (Eval.level_maximum st left right)
  | _ -> ignore (Eval.eval st env leaf)

let[@inline] execute (st : Term.t) env input =
  match input.action with
  | Drop -> ()
  | Replay leaf ->
      Term.enter st;
      discard st env leaf;
      st.depth <- st.depth - 1

(* The ready prefix covers both functions and their common argument.
   A pair of variable bodies reaches the same two frames twice. Enter
   both frames before the first capture, read right to left, and leave
   only on success. No miss is possible after the first entry. *)
let together (st : Term.t) env = function
  | Separate -> false
  | Repeated_maximum (id, i, j) when primitive st id Term.Level_max -> (
      let peek k = Eval.peek_operand (Term.lookup env k) in
      match (peek i, peek j) with
      | This left, This right -> Rigid_level.holds left right
      | _ -> false)
  | Repeated_maximum _ -> false
  | Adjacent slot -> (
      match Eval.drop_variables env slot with
      | right :: left :: _ -> (
          match (Eval.peek_operand right, Eval.peek_operand left) with
          | ( This (Term.VLam (_, { body = Term.Var i; env = xs })),
              This (Term.VLam (_, { body = Term.Var j; env = ys })) )
            when i >= 0 && i <= max_width && j >= 0 && j <= max_width ->
              Term.enter st;
              Term.enter st;
              if i > 0 then ignore (Eval.read_cell st xs (i - 1));
              if j > 0 then ignore (Eval.read_cell st ys (j - 1));
              st.depth <- st.depth - 2;
              true
          | _ -> false)
      | _ -> false)

let[@inline] project (st : Term.t) record field projection =
  Term.enter st;
  Term.tick st;
  let result = Eval.project st record field projection in
  st.depth <- st.depth - 1;
  result

(* [record] is already evaluated. Hidden inputs are next, right to left.
   Every skipped body is a pure, zero-step construction. A replay or the
   final field entry reaches the same depth check before any later work. *)
let run plan (st : Term.t) env record field projection =
  if not (together st env plan.group) then (
    execute st env plan.d;
    execute st env plan.c;
    execute st env plan.b;
    execute st env plan.a);
  project st record field projection

(* The source fixes the global index, but the entry and mode can
   change independently. Always select the current field and projection. *)
let[@inline] eligible (st : Term.t) id =
  if id < 0 || id >= st.global_count then Term.Ordinary_call
  else
    let g = st.globals.(id) in
    match (g.call_plan, g.definition, st.evaluation) with
    | ( (Term.Field_call p as current),
        Term.Function { tree = Some (Term.Bind tree); builtin = None; _ },
        Term.Families { mode = Term.Native; _ } )
      when p.remaining_binders = 4 && p.after_first == tree
           && st.operand_capture = None && st.demand_depth = 0
           && st.call_inference = Term.Unique
           && not (Eval.rewriting_active st) ->
        current
    | _ -> Term.Ordinary_call

let[@inline] current st plan =
  matches st plan.a && matches st plan.b && matches st plan.c
  && matches st plan.d

let[@inline] promote t key =
  if key <> t.recent then (
    t.previous <- t.recent;
    t.recent <- key)

let hit t (st : Term.t) env record key plan field projection =
  if current st plan && ready plan.width env then (
    promote t key;
    #(This (run plan st env record field projection), Hit))
  else (
    t.entries.(key) <- Seen plan.source;
    #(Null, Invalidated))

let lookup t (st : Term.t) env head record =
  match Term.spine4 head with
  | Term.Applied4 (Term.Def id, a, b, c, d) -> (
      match eligible st id with
      | Term.Field_call p -> (
          let #(last, nd) = slice 0 d in
          if last < 0 then #(Null, Bypass)
          else
            let key = last land (slots - 1) in
            match t.entries.(key) with
            | Hot plan when plan.source == head ->
                hit t st env record key plan p.field p.projection
            | Declined (old, stamp) when old == head && stamp = st.solved ->
                #(Null, Skipped)
            | Seen old when old == head -> (
                match prepare st id head a b c last nd with
                | plan ->
                    t.entries.(key) <- Hot plan;
                    (match plan.group with
                    | Adjacent slot when candidate plan.width slot ->
                        t.bodies <- true
                    | _ -> ());
                    #(Null, Prepared)
                | exception Unsupported ->
                    t.entries.(key) <- Declined (head, st.solved);
                    #(Null, Rejected))
            | _ ->
                t.entries.(key) <- Seen head;
                #(Null, Cold))
      | _ -> #(Null, Bypass))
  | _ -> #(Null, Bypass)

let[@inline] resume t (st : Term.t) env record key plan =
  match eligible st plan.id with
  | Term.Field_call p -> hit t st env record key plan p.field p.projection
  | _ -> #(Null, Bypass)

(* Physical identity of immutable syntax implies the same four inputs
   and the same last-meta index. Only these two walks may be skipped. *)
let[@inline] recent t head =
  match t.entries.(t.recent) with
  | Hot plan when plan.source == head -> #(t.recent, This plan)
  | _ -> (
      let key = t.previous in
      match t.entries.(key) with
      | Hot plan when plan.source == head -> #(key, This plan)
      | _ -> #(-1, Null))

let dispatch t (st : Term.t) ~env ~head ~record =
  match recent t head with
  | #(key, This plan) -> resume t st env record key plan
  | #(_, Null) -> lookup t st env head record

(* The path body is entered with a fresh point and an existing environment.
   Its variable arguments go through the strict spine collector. Check the
   tail without allocating the point's binding or forcing a capture. *)
let rec ready_at index = function
  | [] -> false
  | cell :: tail ->
      if index = 0 then Eval.peek_operand cell <> Null
      else ready_at (index - 1) tail

let variable_call operand =
  match Eval.peek_operand operand with
  | This (Term.VLam (_, { body = Term.Var i; env }))
    when i >= 0 && i <= max_width ->
      i = 0 || ready_at (i - 1) env
  | _ -> false

let checked_tail plan env slot =
  ready (plan.width - 1) env
  &&
  match Eval.drop_variables env (slot - 1) with
  | right :: left :: _ -> variable_call right && variable_call left
  | _ -> false

(* Distinct level wrappers and offsets can share an atom. For two
   singleton levels with the same bare rigid, forcing is inert and
   both membership and insertion take the physical-identity branch. *)
let same_atom env i j =
  let peek k = Eval.peek_operand (Term.lookup env (k - 1)) in
  match (peek i, peek j) with
  | ( This (Term.VLevel (_, [ (left, _) ])),
      This (Term.VLevel (_, [ (right, _) ])) ) ->
      Rigid_level.holds left right
  | _ -> false

(* The spine is newest first. Applying the interior point supplies the
   last binder, so variable one selects the first saved argument. Check
   all three cells because ordinary application reads the entire spine. *)
let path_record (st : Term.t) fn =
  match Eval.peek_operand fn with
  | This (Term.VDef (id, [ Term.EApp record; Term.EApp ty; Term.EApp level ]))
    when id >= 0 && id < st.global_count
         && Eval.peek_operand ty <> Null
         && Eval.peek_operand level <> Null -> (
      match st.globals.(id).definition with
      | Term.Function
          {
            tree =
              Some
                (Term.Bind
                  (Term.Bind (Term.Bind (Term.Bind (Term.Body (Term.Var 1))))));
            builtin = None;
            _;
          } ->
          Eval.peek_operand record
      | _ -> Null)
  | _ -> Null

(* The enclosing lambda already owns its frame. Pay for path application,
   then enter and charge the selector, check the two nested input frames,
   and finally project. A resource exit is final at every boundary. *)
let project_path (st : Term.t) record field projection =
  Term.tick st;
  Term.enter st;
  Term.tick st;
  st.depth <- st.depth - 1;
  Term.enter st;
  Term.enter st;
  st.depth <- st.depth - 2;
  project st record field projection

(* A direct instantiation can decline before spending the lambda frame.
   A caller already inside the lambda retains ownership of that frame. *)
type frame = Enter | Borrow

let try_body t (st : Term.t) env prefix key plan frame =
  match (plan.group, Term.spine4 prefix, env) with
  | ( Adjacent slot,
      Term.Applied4
        ( Term.Def path,
          Term.App (Term.App (Term.Def m, Term.Var i), Term.Var j),
          Term.Lam _,
          Term.Var 3,
          Term.Var 2 ),
      fn :: _ )
    when candidate plan.width slot && i > 0 && j > 0 && i < plan.width
         && j < plan.width
         && primitive st path Term.Path_apply
         && primitive st m Term.Level_max -> (
      match eligible st plan.id with
      | Term.Field_call p
        when current st plan && checked_tail plan env slot && same_atom env i j
        -> (
          match path_record st fn with
          | This record ->
              if frame = Enter then Term.enter st;
              promote t key;
              let result = project_path st record p.field p.projection in
              if frame = Enter then st.depth <- st.depth - 1;
              This result
          | Null -> Null)
      | _ -> Null)
  | _ -> Null

let body_call t (st : Term.t) env body point frame =
  match (body, point) with
  | ( Term.App (head, Term.App (Term.App (prefix, Term.Var 1), Term.Var 0)),
      Term.VRigid (_, []) )
    when st.faces.path >= 0 -> (
      match recent t head with
      | #(key, This plan) -> try_body t st env prefix key plan frame
      | #(_, Null) -> Null)
  | _ -> Null

let instantiate t st (closure : Term.closure) point =
  body_call t st closure.env closure.body point Enter

let resume_body t st ~env ~body ~point = body_call t st env body point Borrow
