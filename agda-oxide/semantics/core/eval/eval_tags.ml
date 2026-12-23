(* Recognize just the checked trees whose output constructor is known
   without reading a branch payload. Bound each telescope and clause. *)
exception Unknown

let require cond = if not cond then raise Unknown

let ordinary st d =
  let g = Term.global st d in
  match g.Term.definition with
  | Term.Datatype info when info.Term.defined && not (g.sealed || info.record)
    ->
      info
  | _ -> raise Unknown

let rec target st count = function
  | Term.Pi (_, _, body) when count > 0 ->
      Term.tick st;
      target st (count - 1) body
  | ty when count = 0 -> ty
  | _ -> raise Unknown

(* Every point must return the declared datatype. The indexed
   case uses the first two fields in order, without any patterns.
   Inspect the result of each telescope to exclude path constructors. *)
let points st d info =
  let rec applied n = function
    | Term.Def h -> h = d && n = 0
    | Term.App (t, _) when n > 0 ->
        Term.tick st;
        applied (n - 1) t
    | _ -> false
  in
  require (Array.length info.Term.constructors <= 32 && info.parameters <= 62);
  (match
     target st (info.parameters + info.indices) (Term.global st d).Term.type_
   with
  | Term.Sort (Term.Universe _) -> ()
  | _ -> raise Unknown);
  Array.iter
    (fun c ->
      let meta = Term.constructor_info st c in
      let arity = meta.Term.parameters + meta.fields in
      require (arity <= 64 && not (Term.global st c).Term.sealed);
      let result = target st arity (Term.global st c).Term.type_ in
      match (info.indices, result) with
      | 0, t -> require (applied meta.parameters t)
      | 2, Term.App (Term.App (head, Term.Var x), Term.Var y)
        when meta.fields >= 2 && x = meta.fields - 1 && y = meta.fields - 2 ->
          require (applied meta.parameters head)
      | _ -> raise Unknown)
    info.constructors

let indexed st d =
  let info = ordinary st d in
  require (info.Term.indices = 2);
  points st d info

let root st f =
  let g = Term.global st f in
  match g.Term.definition with
  | Term.Function { Term.tree = Some t; Term.builtin = None; _ }
    when not g.sealed ->
      t
  | _ -> raise Unknown

let rec split st k = function
  | Term.Bind t when k < 64 ->
      Term.tick st;
      split st (k + 1) t
  | Term.Split { slot; data; branches; _ } when k > 0 && slot = k - 1 ->
      (k, data, branches)
  | _ -> raise Unknown

(* An overloaded constructor can be a solved meta applied to its
   context. Only accept a constant solution or its exact eta expansion. *)
let constructor st fn =
  let rec constant count = function
    | Term.Lam (_, body) when count > 0 ->
        Term.tick st;
        constant (count - 1) body
    | Term.Con c when count = 0 -> c
    | Term.Lam (_, Term.App (Term.Con c, Term.Var 0)) when count = 0 -> c
    | _ -> raise Unknown
  in
  let rec parameters n = function
    | Term.App (head, Term.Var _) when n < 32 ->
        Term.tick st;
        parameters (n + 1) head
    | Term.Con c when n = 0 -> c
    | Term.Meta m when n > 0 -> (
        match st.Term.metas.(m).Term.solution with
        | Some (Term.VLam (_, { Term.body; _ })) -> constant (n - 1) body
        | _ -> raise Unknown)
    | _ -> raise Unknown
  in
  parameters 0 fn

(* A checked application combinator can wrap a constructor. Only
   accept an exact, saturated call with the function and argument
   in the last two slots and no intervening case split. *)
let applies st prefix =
  let rec exact n = function
    | Term.Bind t when n > 0 -> exact (n - 1) t
    | Term.Body (Term.App (Term.Var 1, Term.Var 0)) -> n = 0
    | _ -> false
  in
  let rec call n = function
    | Term.App (fn, _) when n < 16 ->
        Term.tick st;
        call (n + 1) fn
    | Term.Def id -> exact (n + 2) (root st id)
    | _ -> false
  in
  call 0 prefix

let select ?(through_apply = false) st d branches c extra result =
  let ci = Term.constructor_info st c in
  require (ci.Term.datatype = d && not (Term.global st c).Term.sealed);
  let rec leaf n extra t =
    if n = 0 then raise Unknown;
    Term.tick st;
    match t with
    | Term.Bound (Term.Var _, t) -> leaf (n - 1) extra t
    | Term.Bind t when extra > 0 -> leaf (n - 1) (extra - 1) t
    | Term.Body body when extra = 0 ->
        let rec head n = function
          | Term.App (Term.App (prefix, fn), _)
            when through_apply && n = 0 && applies st prefix ->
              head 1 (Term.Con (constructor st fn))
          | Term.App (t, _) when n < 64 ->
              Term.tick st;
              head (n + 1) t
          | Term.Con c
            when (Term.constructor_info st c).Term.datatype = result
                 && (Term.constructor_info st c).Term.fields = n
                 && not (Term.global st c).Term.sealed ->
              c
          | _ -> raise Unknown
        in
        head 0 body
    | _ -> raise Unknown
  in
  match Iarray.get branches ci.ordinal with
  | Some (n, t) when n = ci.fields -> leaf 64 extra t
  | _ -> raise Unknown

let candidate st data = function
  | Term.VBlocked (f, _, blocker) when blocker = Term.rigid && f >= 0 -> (
      let n = (Term.datatype_info st data).Term.indices in
      (n = 0 || n = 2)
      &&
      match (Term.global st f).Term.definition with
      | Term.Function { Term.tree = Some _; _ } -> true
      | _ -> false)
  | Term.VDef (f, _) ->
      f = st.Term.faces.transport
      && (Term.datatype_info st data).Term.indices = 2
  | _ -> false
