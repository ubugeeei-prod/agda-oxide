(* A version for opening a datatype family and immediately comparing
   the result. The two rigid levels are observations, never assumptions
   about the next pair of closures. Retain no syntax or environments. *)
type version = {
  head : int;
  field : int;
  projection : int;
  parameter : int;
  receiver : int;
}

type t = {
  mutable candidate : version or_null;
  mutable matches : int;
  mutable remaining : int;
}

type result = Ordinary | Fused | Resumed

type relation_guard =
  Term.t ->
  deferred_left:bool ->
  #(Term.term * Term.operand list * Term.value or_null) ->
  body:Term.term ->
  env:Term.operand list ->
  fresh:Term.value ->
  receiver:#(int * Term.value) ->
  bool

let required = 8
let window = 32
let create () = { candidate = Null; matches = 0; remaining = window }
let ready t = t.matches = required

let eligible (st : Term.t) head =
  match st.evaluation with
  | Term.Families { mode = Term.Native; _ } -> (
      st.call_inference = Term.Unique
      && st.demand_depth = 0 && st.depth < st.max_depth
      && Eval.can_reuse_opening st && head >= 0 && head < st.global_count
      &&
      match st.globals.(head) with
      | { Term.definition = Term.Datatype _; sealed = false; _ } -> true
      | _ -> false)
  | _ -> false

let[@inline] agrees v head field projection parameter receiver =
  v.head = head && v.field = field && v.projection = projection
  && v.parameter = parameter && v.receiver = receiver

(* Count only observed, normally completed comparisons. An enclosing
   call may return after a child has finished the same profile. The
   operands stay unobserved: an unevaluated one is not counted, which
   only delays the profile and never changes a result. *)
let record t head field projection x y =
  if not (ready t) then
    match (x, y) with
    | ( Term.VDef (h, _),
        Term.VDef
          ( k,
            [
              Term.EApp { operand_raw = Term.VLam _ };
              Term.EApp
                { operand_raw = Term.VRigid (receiver, [ Term.EProj (i, p) ]) };
              Term.EApp { operand_raw = Term.VRigid (parameter, []) };
              Term.EApp { operand_raw = Term.VRigid (other, []) };
            ] ) )
      when h = head && k = head && field = i && projection = p
           && parameter = other -> (
        match t.candidate with
        | This v when agrees v head field projection parameter receiver ->
            t.matches <- t.matches + 1
        | _ ->
            t.candidate <- This { head; field; projection; parameter; receiver };
            t.matches <- 1)
    | _ -> ()

type side = Left | Right

let receiver_slots = 31

(* The receiver at index k reads environment slot k - 1. A hint
   chooses a side or an indexed profile, never a result. *)
let[@inline] receiver_slot (c : Term.closure) =
  match c.body with
  | Term.App (Term.App (_, Term.Proj (Term.Var k, _, _)), Term.Lam _)
    when k > 0 && k <= receiver_slots ->
      This (k - 1)
  | _ -> Null

let[@inline] select ~left ~right =
  match receiver_slot right with
  | This _ -> This Right
  | Null -> (
      match receiver_slot left with This _ -> This Left | Null -> Null)

(* Locate both inputs in one bounded walk. A short environment
   declines here so the original opening reports any error in order. *)
let rec skip n env =
  if n = 0 then env
  else
    match env with
    | _ :: _ :: _ :: _ :: rest when n >= 4 -> skip (n - 4) rest
    | _ :: rest -> skip (n - 1) rest
    | [] -> []

let inputs k i env =
  match skip (k - 1) env with
  | [] -> #(Null, Null)
  | receiver :: rest -> (
      match skip (i - k - 1) rest with
      | param :: _ -> #(Eval.peek_operand receiver, Eval.peek_operand param)
      | [] -> #(Null, Null))

(* Read both datatype applications with the same bounded syntax test.
   Check the final lambda before inspecting the rest of the spine. *)
type source =
  | Other
  | Family of
      int * int * int * int * int * Term.binder @@ global * Term.term @@ global

let[@inline always] [@zero_alloc] source = function
  | Term.App (prefix, Term.Lam (binder, body)) -> (
      match prefix with
      | Term.App
          ( Term.App (Term.App (Term.Def head, Term.Var i), Term.Var j),
            Term.Proj (Term.Var k, field, projection) )
        when k > 0 && k < i && i <= receiver_slots + 1 && j = i ->
          exclave_ Family (head, field, projection, k, i, binder, body)
      | _ -> Other)
  | _ -> Other

let restore v parameter env fresh binder body =
  let family = { Term.body; env = { Term.operand_raw = fresh } :: env } in
  let field =
    Term.VRigid (v.receiver, [ Term.EProj (v.field, v.projection) ])
  in
  Term.VDef
    ( v.head,
      Term.spine_of [ parameter; parameter; field; Term.VLam (binder, family) ]
    )

let resume side v parameter fresh (deferred : Term.closure) binder body value
    (compare @ local) =
  let restored = restore v parameter deferred.env fresh binder body in
  (match side with
  | Right -> compare value restored
  | Left -> compare restored value);
  Resumed

(* Open the other side once if the second syntax or input guard misses.
   A materialized relation already has its point at the head of its list. *)
let open_one side st v parameter fresh (deferred : Term.closure) binder body
    other k receiver_value (relation @ local) (compare @ local) =
  let value = Eval.instantiate st other fresh in
  match Eval.observed st value with
  | Term.VDef
      ( h,
        [
          Term.EApp { operand_raw = Term.VLam (_, live) };
          Term.EApp { operand_raw = Term.VRigid (r, [ Term.EProj (i, p) ]) };
          Term.EApp { operand_raw = Term.VRigid (a, []) };
          Term.EApp { operand_raw = Term.VRigid (b, []) };
        ] )
    when a = b && agrees v h i p a r && st.fuel > 0
         && relation st ~deferred_left:(side = Left)
              #(live.body, live.env, Null)
              ~body ~env:deferred.env ~fresh
              ~receiver:#(k + 1, receiver_value) ->
      Term.tick st;
      Fused
  | _ -> resume side v parameter fresh deferred binder body value compare

(* The selected side has established eligibility for this datatype.
   If both applications have the observed rigid arguments, one depth
   slot covers both inert openings. Preserve the entry high-water mark.
   The kernel may share a receiver slot only if it names that receiver
   in both environments. Zero disables reuse when the indices differ. *)
let open_pair side st v parameter fresh (deferred : Term.closure) binder body
    (other : Term.closure) k receiver_value (relation @ local) (compare @ local)
    =
  let single () =
    open_one side st v parameter fresh deferred binder body other k
      receiver_value relation compare
  in
  match source other.body with
  | Family (h, field, projection, r, i, b, inner)
    when v.head = h && v.field = field && v.projection = projection
         && st.Term.fuel > 0 -> (
      match inputs r i other.env with
      | #(This (Term.VRigid (x, [])), This (Term.VRigid (a, []) as arg))
        when a = v.parameter && x = v.receiver ->
          Term.enter st;
          st.depth <- st.depth - 1;
          let slot = if r = k then k + 1 else 0 in
          if
            relation st ~deferred_left:(side = Left)
              #(inner, other.env, This fresh)
              ~body ~env:deferred.env ~fresh ~receiver:#(slot, receiver_value)
          then (
            Term.tick st;
            Fused)
          else
            let value = restore v arg other.env fresh b inner in
            resume side v parameter fresh deferred binder body value compare
      | _ -> single () [@nontail])
  | _ -> single () [@nontail]

let ordinary st fresh left right (compare @ local) =
  let y = Eval.instantiate st right fresh in
  let x = Eval.instantiate st left fresh in
  compare x y;
  Ordinary

let read_on side t st ~fresh ~(left : Term.closure) ~(right : Term.closure)
    ~(relation @ local) ~(compare @ local) =
  let ordinary () = ordinary st fresh left right compare in
  let #(deferred, other) =
    match side with Right -> #(right, left) | Left -> #(left, right)
  in
  match source deferred.body with
  | Family (head, field, projection, k, i, binder, body) when eligible st head
    -> (
      match t.candidate with
      | This v when ready t -> (
          match inputs k i deferred.env with
          | #( This (Term.VRigid (r, []) as receiver_value),
               This (Term.VRigid (a, []) as parameter) )
            when agrees v head field projection a r ->
              open_pair side st v parameter fresh deferred binder body other k
                receiver_value relation compare
          | _ -> ordinary () [@nontail])
      | _ when t.remaining > 0 ->
          (* Reserve before a recursive comparison can spend this sample.
             An exception cannot publish an observation. *)
          t.remaining <- t.remaining - 1;
          let y = Eval.instantiate st right fresh in
          let x = Eval.instantiate st left fresh in
          let before = st.fuel in
          compare x y;
          (if before - st.fuel = 1 then
             match side with
             | Right -> record t head field projection x y
             | Left -> record t head field projection y x);
          Ordinary
      | _ -> ordinary () [@nontail])
  | _ -> ordinary () [@nontail]

let read t st ~fresh ~left ~right ~relation ~compare =
  read_on Right t st ~fresh ~left ~right ~relation ~compare

module Trial = struct
  module R = Admission.Residual

  type profile = t

  type t = {
    meter : R.t;
    mutable decision : R.decision;
    mutable version : profile or_null;
  }

  let fresh_profile = create

  let create policy =
    { meter = R.create policy; decision = R.Observe; version = Null }

  let decision t = t.decision

  let[@inline] reserve t =
    let ticket = R.enter t.meter in
    let d = R.decision ticket in
    t.decision <- d;
    if d = R.Drop then t.version <- Null;
    ticket

  let skip t = if t.decision = R.Observe then ignore (reserve t)

  let read t st ~fresh ~left ~right ~(relation @ local) ~(compare @ local) =
    let run profile = read profile st ~fresh ~left ~right ~relation ~compare in
    match (t.decision, t.version) with
    | Keep, This profile -> run profile [@nontail]
    | Drop, _ -> ordinary st fresh left right compare
    | _ ->
        let ticket = reserve t in
        if t.decision = Drop then ordinary st fresh left right compare
        else
          let profile =
            match t.version with
            | This profile -> profile
            | Null ->
                let profile = fresh_profile () in
                t.version <- This profile;
                profile
          in
          let outcome = run profile in
          if outcome = Fused then R.credit t.meter ticket;
          outcome
end

let[@inline] probing profile due =
  if ready profile then due else profile.remaining > 0

module Sampled = struct
  module R = Admission.Residual
  module S = R.Sample

  type profile = t

  type t = {
    stream : S.t;
    profile : profile;
    meter : R.t or_null;
    mutable decision : R.decision;
    mutable first : bool;
  }

  type ticket = #{ probe : S.ticket; trial : R.ticket or_null; attempt : bool }

  let create stream ~trial =
    let meter, decision =
      match trial with
      | None -> (Null, R.Drop)
      | Some policy -> (This (R.create policy), R.Observe)
    in
    { stream; profile = create (); meter; decision; first = true }

  let decision t = t.decision

  let[@inline] enter t =
    let probe = S.enter t.stream ~first:t.first in
    if t.first then t.first <- false;
    let trial =
      match t.meter with
      | This meter when t.decision = R.Observe ->
          let k = R.enter meter in
          t.decision <- R.decision k;
          This k
      | _ -> Null
    in
    (* Keep the same bounded training prefix as the unrestricted rule.
       After rejection retain only its shape for the occasional probe. *)
    let attempt = t.decision <> R.Drop || probing t.profile (S.due probe) in
    #{ probe; trial; attempt }

  let read t k st ~fresh ~left ~right ~(relation @ local) ~(compare @ local) =
    if not k.#attempt then ordinary st fresh left right compare
    else
      let result = read t.profile st ~fresh ~left ~right ~relation ~compare in
      if result = Fused then (
        if S.due k.#probe then S.credit t.stream k.#probe;
        match (t.meter, k.#trial) with
        | This meter, This ticket -> R.credit meter ticket
        | _ -> ());
      result
end

module Indexed = struct
  module Shared = Admission.Residual.Sample.Shared

  let slots = receiver_slots
  let[@inline] slot c = receiver_slot c

  type profile = t
  type history = Shared.t

  type t = {
    history : history;
    profiles : profile or_null array;
    mutable first : bool;
  }

  let history ~stride ~seed = Shared.create ~slots ~stride ~seed
  let review, review_group = Shared.(review, review_group)

  let start history =
    { history; profiles = Array.make slots Null; first = true }

  let skip t =
    Shared.skip t.history ~first:t.first;
    if t.first then t.first <- false

  let read t st ~active ~fresh ~left ~right ~(relation @ local)
      ~(compare @ local) =
    match slot right with
    | Null ->
        skip t;
        ordinary st fresh left right compare
    | This i ->
        let k = Shared.enter t.history ~first:t.first ~slot:i in
        if t.first then t.first <- false;
        let profile =
          match t.profiles.(i) with
          | This p -> p
          | Null ->
              let p = create () in
              t.profiles.(i) <- This p;
              p
        in
        if active || probing profile (Shared.due k) then (
          let result = read profile st ~fresh ~left ~right ~relation ~compare in
          if result = Fused then Shared.finish k ~last:i;
          result)
        else ordinary st fresh left right compare
end
