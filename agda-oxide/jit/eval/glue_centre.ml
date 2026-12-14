(* Specialize the right endpoint of a completed Glue opening. Treat every
   capture, the point and the erased proof as opaque. Only the value handed
   to the fibre proof carries [Moved]. No observation of its shape is legal. *)
type value =
  | Opaque
  | Moved
  | Pair of value * value
  | Identity
  | Partial of int * value list
  | Blocked of int iarray * value list

type t = { ticks : int; entries : int }

type analysis = {
  st : Term.t;
  mutable budget : int;
  mutable cost : int;
  mutable depth : int;
}

let max_args = 8
let max_visits = 256

let visit a =
  if a.budget = 0 then raise_notrace Exit;
  a.budget <- a.budget - 1

let enter a =
  visit a;
  a.depth <- a.depth + 1

let global a id =
  if id < 0 || id >= a.st.global_count then raise Exit;
  a.st.globals.(id)

let lookup env i =
  if i < 0 then raise Exit;
  match List.nth_opt env i with Some x -> x | None -> raise Exit

let first = function Pair (x, _) -> x | _ -> raise Exit
let second = function Pair (_, y) -> y | _ -> raise Exit

(* No demands, rewriting, data splits, primitive applications or surplus
   arguments. Walk discarded fields too. They can spend fuel or fail.
   The budget is shared by every expansion, including solved metas. *)
let rec eval a env term =
  visit a;
  match term with
  | Term.Var i -> lookup env i
  | Term.Lam (_, Term.Var 0) -> Identity
  | Term.App (Term.App (Term.Con id, x), y)
    when id <> a.st.nat_zero && id <> a.st.nat_suc ->
      (match (global a id).definition with
      | Term.Constructor { fields = 2; _ } -> ()
      | _ -> raise Exit);
      let y = eval a env y in
      Pair (eval a env x, y)
  | Term.App (Term.Var i, x) -> apply a (lookup env i) (eval a env x)
  (* Exclude [eval]'s physically shared argument and [case_body]'s
     binary observer. Their charges need a separate derivation. *)
  | Term.App (Term.App (Term.Def _, (Term.App _ as x)), y) when x == y ->
      raise Exit
  | Term.App
      ( Term.App (Term.App (Term.Def _, Term.Var 1), Term.Var 0),
        Term.App (Term.App (Term.Def _, Term.Var 1), Term.Var 0) ) ->
      raise Exit
  | Term.App _ -> collect a env 0 [] term
  | _ -> raise Exit

(* Every accepted application has at least one operand. A solved
   meta must consume the entire argument list in one group of lambdas.
   No closure captures from outside that group may supply a value. *)
and collect a env n args = function
  | Term.App (head, arg) when n < max_args ->
      let value = eval a env arg in
      collect a env (n + 1) (value :: args) head
  | Term.Def id -> call a id args
  | Term.Meta id when id >= 0 && id < a.st.meta_count -> (
      match a.st.metas.(id).solution with
      | Some (Term.VLam (_, { env = []; body })) -> (
          enter a;
          match Eval.applied_leaf body (n - 1) with
          | This leaf -> eval a (List.rev args) leaf
          | Null -> raise Exit)
      | _ -> raise Exit)
  | _ -> raise Exit

(* Binding partial applications is free of ticks. A saturated leaf
   consumes one and must have already finished demand discovery. *)
and call a id args =
  enter a;
  let g = global a id in
  let rec bind env args tree =
    visit a;
    match (tree, args) with
    | Term.Bind t, x :: xs -> bind (x :: env) xs t
    | Term.Bind _, [] -> Partial (id, env)
    | Term.Body body, [] when g.demand_sites = Term.Sites_absent ->
        a.cost <- a.cost + 1;
        eval a env body
    | Term.Copattern { fields; _ }, [] when List.length env = 2 ->
        Blocked (fields, env)
    | _ -> raise Exit
  in
  match (g.definition, g.call_plan) with
  | _, Term.Field_call _ -> raise Exit
  | Term.Function { tree = Some (Term.Bind _ as tree); builtin = None; _ }, _
    when not g.sealed ->
      bind [] args tree
  | _ -> raise Exit

and apply a f arg =
  match f with
  | Identity ->
      enter a;
      arg
  | Partial (id, env) when List.length env < max_args ->
      call a id (List.rev (arg :: env))
  | _ -> raise Exit

(* A rigid two-argument copattern reaches its field directly. The mapped
   composition and identity-cast rules require other spine lengths. *)
let proof a = function
  | Pair (f, _) -> f
  | Blocked (fields, env) when Iarray.length fields > 0 ->
      a.cost <- a.cost + 1;
      call a (Iarray.get fields 0) (List.rev env)
  | _ -> raise Exit

let prepare (st : Term.t) inputs body =
  if st.demand_depth <> 0 || List.compare_length_with inputs max_args > 0 then
    Null
  else
    (* Selection costs one tick and one entry. Counting all entries
       bounds the peak, even when different calls share a depth. *)
    let a = { st; budget = max_visits; cost = 1; depth = 1 } in
    try
      let env = Opaque :: Opaque :: List.map (fun _ -> Opaque) inputs in
      let equiv = second (eval a env body) in
      let f = proof a (second equiv) in
      match first (first (apply a f Moved)) with
      | Moved -> This { ticks = a.cost; entries = a.depth }
      | _ -> Null
    with Exit -> Null
