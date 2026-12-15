(* The two solved calls in a path can each select an argument from the
   entire local telescope. Their environments include the fresh point,
   whereas the path function consumes only the captured prefix. *)
type selection = { meta : int; code : Term.term; slot : int }

type t = {
  source : Term.term;
  glue : int;
  eliminator : int;
  consumer : int;
  level : Term.term;
  family : Term.term;
  start : Term.term;
  stop : Term.term;
  arity : int;
  head : int;
  tree : Term.tree;
  leaf : Term.term;
  first : selection;
  second : selection;
  witness : int;
}

let max_slots = 32

(* In the checker's projected relation match, this case has a variable
   head on the left instead of an application. No captures are needed. *)
let[@inline always] [@zero_alloc] candidate ~(left : Term.closure)
    ~(right : Term.closure) =
  match (left.body, right.body) with
  | Term.App (Term.Var _, Term.App (_, Term.Var 0)), Term.App (_, Term.Lam _) ->
      true
  | _ -> false

let eligible (st : Term.t) =
  match st.evaluation with
  | Term.Families { mode = Term.Native; _ } ->
      st.call_inference = Term.Unique
      && st.demand_depth = 0 && Eval.can_reuse_opening st
  | _ -> false

let glue_type (st : Term.t) id =
  id >= 0 && id < st.global_count
  &&
  match st.globals.(id).definition with
  | Term.Primitive (Term.Kan (Term.Glue_type _, _)) -> true
  | _ -> false

let path_apply (st : Term.t) id =
  st.faces.path >= 0 && id >= 0 && id = st.faces.path_elim
  && id < st.global_count
  && (not st.globals.(id).sealed)
  && st.globals.(id).definition = Term.Primitive Term.Path_apply

(* Exclude the separate field dispatch in [Eval.eval_application_from].
   There are always surplus arguments, so unary family dispatch cannot fire. *)
let tree (st : Term.t) id =
  if id < 0 || id >= st.global_count then Null
  else
    let g = st.globals.(id) in
    match (g.definition, g.call_plan) with
    | _, Term.Field_call _ -> Null
    | Term.Function { tree = Some root; builtin = None; _ }, _ when not g.sealed
      ->
        This root
    | _ -> Null

let rec variables next = function
  | Term.App (f, Term.Var i) when i = next && next <= max_slots ->
      variables (next + 1) f
  | head -> #(head, next - 1)

let rec body n tree =
  match tree with
  | Term.Bind rest when n > 0 -> body (n - 1) rest
  | Term.Body leaf when n = 0 -> leaf
  | _ -> raise Exit

let selection (st : Term.t) n arg =
  match variables 0 arg with
  | #(Term.Meta meta, last) when last = n && meta >= 0 && meta < st.meta_count
    -> (
      match st.metas.(meta).solution with
      | Some (Term.VLam (_, c)) -> (
          match Eval.applied_leaf c.body n with
          | This (Term.Var slot) when slot >= 0 && slot <= n ->
              { meta; code = c.body; slot }
          | _ -> raise Exit)
      | _ -> raise Exit)
  | _ -> raise Exit

let prepare st glue (left : Term.closure) =
  match left.body with
  | Term.App (Term.Var k, Term.App (path_call, Term.Var 0)) -> (
      match Term.spine4 path_call with
      | Term.Applied4
          ( Term.App (Term.Def eliminator, level),
            family,
            start,
            stop,
            Term.App (Term.App (Term.App (prefix, x), y), Term.Var w) )
        when path_apply st eliminator -> (
          match variables 1 prefix with
          | #(Term.Def head, n)
            when n > 0 && k > 0 && k <= n && w >= 0 && w <= n -> (
              match tree st head with
              | This root ->
                  let leaf = body n root in
                  let first = selection st n x in
                  let second = selection st n y in
                  This
                    {
                      source = left.body;
                      glue;
                      eliminator;
                      consumer = k - 1;
                      level;
                      family;
                      start;
                      stop;
                      arity = n;
                      head;
                      tree = root;
                      leaf;
                      first;
                      second;
                      witness = w;
                    }
              | Null -> Null)
          | _ -> Null)
      | _ -> Null)
  | _ -> Null

let observe st ~left ~opened ~right =
  match (opened, right) with
  | ( Term.VDef (glue, [ _; _; _; _; _; _ ]),
      Term.VDef (other, [ _; _; _; _; _; _ ]) )
    when glue = other && eligible st && glue_type st glue -> (
      try prepare st glue left with Exit -> Null)
  | _ -> Null

let valid (st : Term.t) s =
  s.meta < st.meta_count
  &&
  match st.metas.(s.meta).solution with
  | Some (Term.VLam (_, c)) -> c.body == s.code
  | _ -> false

(* On a rigid point both interval primitives are stuck. The outer
   primitive cannot pick a side, so build the three retained spines
   directly. Only the base still needs general evaluation. *)
let app operand_raw = Term.EApp { Term.operand_raw }

let open_face st point join neg =
  Term.charge st 2;
  let opposite = Term.VDef (neg, [ app point ]) in
  Term.VDef (join, [ app point; app opposite ])

let live (st : Term.t) id =
  id >= 0 && id < st.global_count && not st.globals.(id).sealed

let rec level_slot i env =
  match env with
  | [] -> Null
  | level :: _ when i = 1 -> Eval.peek_operand level
  | _ :: rest -> level_slot (i - 1) rest

let open_right p st ~fresh ~(right : Term.closure) =
  match (fresh, right.body) with
  | ( Term.VRigid (_, []),
      Term.App (Term.App (prefix, Term.Lam (s, side)), Term.Lam (e, equiv)) )
    -> (
      match Term.spine4 prefix with
      | Term.Applied4
          ( Term.Def h,
            Term.Var i,
            Term.Var j,
            base,
            Term.App
              ( Term.App (Term.Def join, Term.App (Term.Def neg, Term.Var 0)),
                Term.Var 0 ) )
        when h = p.glue && i = j && i > 0 && i <= max_slots && eligible st
             && live st h && glue_type st h && live st join && live st neg
             && st.globals.(join).definition = Term.Primitive Term.Interval_max
             &&
             match st.globals.(neg).definition with
             | Term.Primitive (Term.Interval_negation _) -> true
             | _ -> false -> (
          match level_slot i right.env with
          | Null -> Null
          | This level ->
              Term.enter st;
              let env = { Term.operand_raw = fresh } :: right.env in
              let equiv = Term.VLam (e, { env; body = equiv }) in
              let side = Term.VLam (s, { env; body = side }) in
              let face = open_face st fresh join neg in
              let base = Eval.eval st env base in
              st.depth <- st.depth - 1;
              This
                (Term.VDef
                   ( h,
                     [
                       app equiv;
                       app side;
                       app face;
                       app base;
                       app level;
                       app level;
                     ] )))
      | _ -> Null)
  | _ -> Null

(* Only inspect readiness here. The ordinary collector reads the entire
   prefix. A future suspended cell must go back to that collector before
   any work has been charged. *)
let rec ready n = function
  | [] -> n = 0
  | x :: more -> (
      n > 0
      &&
      match Eval.peek_operand x with
      | Null -> false
      | This _ -> ready (n - 1) more)

let read st fresh env i = if i = 0 then fresh else Eval.read_cell st env (i - 1)

let select st fresh env s =
  Term.enter st;
  let x = read st fresh env s.slot in
  st.Term.depth <- st.depth - 1;
  x

(* The path call and its application can perform fresh bound searches,
   nested transports and arbitrary reductions. Keep all of them live. *)
let open_path p st env fresh fn =
  Term.enter st;
  Term.tick st;
  let witness = read st fresh env p.witness in
  let y = select st fresh env p.second in
  let x = select st fresh env p.first in
  Term.enter st;
  let original =
    Eval.leaf_body st p.head p.leaf
      (Eval.bind_slice env [] [])
      [ x; y; witness ]
  in
  st.depth <- st.depth - 1;
  let path = Eval.force st original in
  let image =
    match Eval.path_body st path fresh with
    | This v -> v
    | Null ->
        Eval.stuck_path st
          ({ Term.operand_raw = fresh } :: env)
          p.eliminator p.level p.family p.start p.stop original fresh fresh path
          []
  in
  let result = Eval.apply st fn image in
  st.depth <- st.depth - 1;
  result

let run p st ~fresh ~(left : Term.closure) ~right =
  match (right, fresh) with
  | Term.VDef (h, [ _; _; _; _; _; _ ]), Term.VRigid (_, [])
    when h = p.glue && left.body == p.source && eligible st && glue_type st h
         && path_apply st p.eliminator && valid st p.first && valid st p.second
         && (match tree st p.head with
            | This root -> root == p.tree
            | Null -> false)
         && ready p.arity left.env -> (
      match Eval.peek_operand (Term.lookup left.env p.consumer) with
      | This
          (Term.VLam (_, { body = Term.Var 0 | Term.Proj (Term.Var 0, _, _); _ })
           as fn) ->
          This (open_path p st left.env fresh fn)
      | _ -> Null)
  | _ -> Null
