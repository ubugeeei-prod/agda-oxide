(* A function bound to an arithmetic builtin computes on literals by the
   kernel's own arithmetic. That agrees with its clauses only if they define
   the same function, so the binding is refused unless the function has the
   builtin's type and satisfies its defining equations on open terms. The
   equations cover every constructor form and recurse structurally, so they
   determine the function on all numerals. *)

let needed (request : Builtin_request.t) role =
  match Session.builtin request.state role with
  | Some id -> id
  | None ->
      Builtin_request.fail request
        ("this builtin needs the builtin " ^ role ^ " first")

let call core id arguments =
  List.fold_left (Eval.apply core) (Eval.eval core [] (Term.Def id)) arguments

let constructor (request : Builtin_request.t) role =
  Eval.eval request.state.core [] (Term.Con (needed request role))

let zero request = constructor request "ZERO"

let suc (request : Builtin_request.t) value =
  Eval.apply request.state.core (constructor request "SUC") value

(* The equations of [f] over the open numbers [m] and [n]. Commutative
   operations may recurse on either argument. *)
let satisfies_binary_equations (request : Builtin_request.t) kind f =
  let zero = zero request and suc = suc request in
  let m = Term.VRigid (0, []) and n = Term.VRigid (1, []) in
  let same = Unify.convertible request.state.core 2 in
  match kind with
  | Term.Nat_plus ->
      (same (f zero n) n && same (f (suc m) n) (suc (f m n)))
      || (same (f m zero) m && same (f m (suc n)) (suc (f m n)))
  | Term.Nat_minus ->
      (* If the second argument is blocked by matching on the first,
         checking the two constructor forms establishes the same base. *)
      (same (f n zero) n
      || (same (f zero zero) zero && same (f (suc n) zero) (suc n)))
      && same (f zero (suc m)) zero
      && same (f (suc n) (suc m)) (f n m)
  | Term.Nat_times ->
      let plus = call request.state.core (needed request "NATPLUS") in
      let adds summand smaller result =
        same result (plus [ summand; smaller ])
        || same result (plus [ smaller; summand ])
      in
      (same (f zero n) zero && adds n (f m n) (f (suc m) n))
      || (same (f m zero) zero && adds m (f m n) (f m (suc n)))
  | Term.Nat_equal ->
      let yes = constructor request "TRUE"
      and no = constructor request "FALSE" in
      same (f zero zero) yes
      && same (f zero (suc n)) no
      && same (f (suc m) zero) no
      && same (f (suc m) (suc n)) (f m n)
  | Term.Nat_less ->
      let yes = constructor request "TRUE"
      and no = constructor request "FALSE" in
      same (f zero zero) no
      && same (f (suc m) zero) no
      && same (f zero (suc n)) yes
      && same (f (suc m) (suc n)) (f m n)
  | Term.Nat_div_helper | Term.Nat_mod_helper ->
      raise (Term.Internal "a division helper has four arguments")

(* On four literals the kernel divides instead of running the clauses. *)
let satisfies_division_equations (request : Builtin_request.t) kind f =
  let zero = zero request and suc = suc request in
  let k = Term.VRigid (0, []) and m = Term.VRigid (1, []) in
  let n = Term.VRigid (2, []) and j = Term.VRigid (3, []) in
  let same = Unify.convertible request.state.core 4 in
  let restart, advance =
    if kind = Term.Nat_div_helper then (suc k, k) else (zero, suc k)
  in
  same (f k m zero j) k
  && same (f k m (suc n) zero) (f restart m n m)
  && same (f k m (suc n) (suc j)) (f advance m n j)

let verify (request : Builtin_request.t) kind id =
  let core = request.state.core in
  let nat = Term.Def (needed request "NATURAL") in
  let operands, result =
    match kind with
    | Term.Nat_plus | Term.Nat_minus | Term.Nat_times -> ([ nat; nat ], nat)
    | Term.Nat_equal | Term.Nat_less ->
        ([ nat; nat ], Term.Def (needed request "BOOL"))
    | Term.Nat_div_helper | Term.Nat_mod_helper -> ([ nat; nat; nat; nat ], nat)
  in
  let signature = List.fold_right Signature_terms.arrow operands result in
  if not (Builtin_request.has_type request id signature) then
    Builtin_request.fail request
      "this function does not have the type of the builtin";
  (* Applying a function of another type to these arguments need not make
     sense, so the equations wait for the type. *)
  let correct =
    match kind with
    | Term.Nat_div_helper | Term.Nat_mod_helper ->
        satisfies_division_equations request kind (fun k m n j ->
            call core id [ k; m; n; j ])
    | _ ->
        satisfies_binary_equations request kind (fun left right ->
            call core id [ left; right ])
  in
  if not correct then
    Builtin_request.fail request
      "this function does not satisfy the defining equations of the builtin"

let bind_function request kind =
  let id = Builtin_request.global_in_scope request in
  match Builtin_request.definition request id with
  | Term.Function fn ->
      verify request kind id;
      Builtin_request.bind request id;
      fn.Term.builtin <- Some kind
  | _ -> Builtin_request.fail request "this builtin must be a defined function"
