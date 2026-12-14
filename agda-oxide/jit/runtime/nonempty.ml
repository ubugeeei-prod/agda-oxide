(* The admitted projections can observe only these two properties of the input. *)
type t = { head : int; length : int }

let of_naturals xs =
  let length = Iarray.length xs in
  if length > 0 && Iarray.for_all (fun n -> n >= 0) xs then
    Some { head = Iarray.get xs 0; length }
  else None

let of_decimal_list text =
  let stop = String.length text in
  let rec start pos count head =
    if pos = stop then None
    else
      let digit = Char.code text.[pos] - Char.code '0' in
      if digit < 0 || digit > 9 then None else digits (pos + 1) count head digit
  and digits pos count head n =
    if pos = stop || text.[pos] = ',' then
      let head = if count = 0 then n else head in
      let length = count + 1 in
      if pos = stop then Some { head; length } else start (pos + 1) length head
    else
      let digit = Char.code text.[pos] - Char.code '0' in
      if
        digit < 0 || digit > 9
        || n > max_int / 10
        || (n = max_int / 10 && digit > max_int mod 10)
      then None
      else digits (pos + 1) count head ((10 * n) + digit)
  in
  start 0 0 0

type leaf = Head | Predecessor | Length | Literal of int
type slot = Number of leaf | Flag | Vector | Tail | Parameter
type plan = { no : leaf; yes : leaf }

let select plan vector input =
  match if input then plan.yes else plan.no with
  | Head -> vector.head
  | Predecessor -> vector.length - 1
  | Length -> vector.length
  | Literal n -> n

let refuse () =
  Scalar.unsupported "expected a nonempty indexed Nat vector projection"

(* Check the family structurally, including both constructor result indices.
   This admits local Vec declarations with different names. *)
let layout checked ~levels vec nat zero suc =
  let parameters = if levels then 2 else 1 in
  let application parameter index = function
    | Core.App (Core.App (family, Core.Var p), i) when p = parameter && index i
      -> (
        match family with
        | Core.Def id -> (not levels) && id = vec
        | Core.App (Core.Def id, Core.Var level) ->
            levels && id = vec && level = p + 1
        | _ -> false)
    | _ -> false
  in
  let is_zero = function
    | Core.Lit (Core.Nat 0) -> true
    | Con c -> c = zero
    | _ -> false
  in
  let is_tail = function Core.Var 1 -> true | _ -> false in
  let is_successor = function
    | Core.App (Core.Con c, Core.Var 2) -> c = suc
    | _ -> false
  in
  let constructor id ordinal fields =
    match Scalar.definition checked id with
    | signature, Core.Constructor info
      when info.datatype = vec && info.ordinal = ordinal
           && info.parameters = parameters
           && info.fields = fields -> (
        if not levels then signature
        else
          match signature with
          | Core.Pi (_, Core.Def level, rest) when level = Core.level_type ->
              rest
          | _ -> refuse ())
    | _ -> refuse ()
  in
  match Scalar.definition checked vec with
  | ( _,
      Core.Datatype
        {
          defined = true;
          record = false;
          parameters = count;
          indices = 1;
          constructors = [| nil; cons |];
          _;
        } )
    when count = parameters -> (
      match (constructor nil 0 0, constructor cons 1 3) with
      | ( Core.Pi (_, _, nil_result),
          Core.Pi
            ( _,
              _,
              Core.Pi
                ( _,
                  Core.Def n,
                  Core.Pi
                    (element, Core.Var 1, Core.Pi (tail, tail_type, cons_result))
                ) ) )
        when n = nat && (not element.irrelevant) && (not element.erased)
             && (not tail.irrelevant) && (not tail.erased)
             && application 0 is_zero nil_result
             && application 2 is_tail tail_type
             && application 3 is_successor cons_result ->
          ()
      | _ -> refuse ())
  | _ -> refuse ()

let projections checked ~nat ~bool ~vec ~zero ~suc tree =
  let remaining = ref 256 in
  let slot env i =
    match List.nth_opt env i with Some s -> s | None -> refuse ()
  in
  let spend () =
    if !remaining = 0 then raise_notrace (Scalar.Refused Scalar.Resource_limit);
    decr remaining
  in
  let rec operand input env = function
    | Core.Var i when i >= 0 -> slot env i
    | Core.Lit (Core.Nat n) when n >= 0 -> Number (Literal n)
    | Core.Con c when c = zero -> Number (Literal 0)
    | Core.App (Core.Con c, Core.Var i)
      when c = suc && i >= 0 && slot env i = Number Predecessor ->
        Number Length
    | Core.Def id when id = nat || id = Core.level_zero -> Parameter
    | Core.App _ as term -> application input env [] term
    | _ -> refuse ()
  and application input env args term =
    spend ();
    match term with
    | Core.App (fn, arg) ->
        let arg = operand input env arg in
        application input env (arg :: args) fn
    | Core.Def id -> (
        match Scalar.definition checked id with
        | _, Core.Function { tree = Some body; constant = None; builtin = None }
          ->
            Number (run input [] 0 args body)
        | _ -> refuse ())
    | Core.Meta id -> (
        (* Elaborated implicit arguments may be closed lambdas applied
           to local variables. Replay only a solved, empty-environment
           closure whose body belongs to the same bounded fragment. *)
        match (Check.Hir.meta checked id, args) with
        | (_, _, _, Some (Core.VLam (_, { env = []; body }))), arg :: rest ->
            instantiate input [ arg ] rest body
        | _ -> refuse ())
    | _ -> refuse ()
  and instantiate input env args body =
    spend ();
    match (args, body) with
    | arg :: rest, Core.Lam (_, body) ->
        instantiate input (arg :: env) rest body
    | [], body -> operand input env body
    | _ -> refuse ()
  and run input env size args tree =
    spend ();
    match (tree, args) with
    | Core.Bind next, x :: rest -> run input (x :: env) (size + 1) rest next
    | Core.Bound (term, next), _ ->
        run input (operand input env term :: env) (size + 1) args next
    | Core.Split { slot = i; data; branches; _ }, _ when i >= 0 && i < size -> (
        match (slot env (size - 1 - i), branches) with
        | Flag, [: Some (0, no); Some (0, yes) :] when data = bool ->
            run input env size args (if input then yes else no)
        | Vector, [: None; Some (3, cons) :] when data = vec ->
            run input
              (Tail :: Number Head :: Number Predecessor :: env)
              (size + 3) args cons
        | _ -> refuse ())
    | Core.Body body, [] -> (
        match operand input env body with Number leaf -> leaf | _ -> refuse ())
    | _ -> refuse ()
  in
  let run input = run input [] 0 [ Number Predecessor; Flag; Vector ] tree in
  let no = run false in
  { no; yes = run true }

let compile checked ~entry =
  match Scalar.definition checked entry with
  | ( Core.Pi
        ( index,
          Core.Def nat,
          Core.Pi
            ( flag,
              Core.Def bool,
              Core.Pi
                ( xs,
                  Core.App
                    ( Core.App (family, Core.Def element),
                      Core.App (Core.Con succ, Core.Var 1) ),
                  Core.Def result ) ) ),
      Core.Function { tree = Some tree; constant = None; builtin = None } )
    when index.visibility = Core.Implicit
         && flag.visibility = Core.Explicit
         && xs.visibility = Core.Explicit
         && (not (flag.irrelevant || xs.irrelevant || flag.erased || xs.erased))
         && nat = result && nat = element ->
      let vec, levels =
        match family with
        | Core.Def id -> (id, false)
        | Core.App (Core.Def id, _) -> (id, true)
        | _ -> refuse ()
      in
      let numbers = Scalar.natural_layout checked nat in
      if numbers.suc <> succ then refuse ();
      ignore (Scalar.boolean_layout checked bool);
      layout checked ~levels vec nat numbers.zero succ;
      projections checked ~nat ~bool ~vec ~zero:numbers.zero ~suc:numbers.suc
        tree
  | _ -> refuse ()
