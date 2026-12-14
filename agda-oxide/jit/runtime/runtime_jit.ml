type value = Bool of bool | Nat of int

module Constants = Scalar.Make (struct
  type t = unit
  type value = int

  let literal () n = n
  let binary () _ ~magnitude _ _ = magnitude

  let branch () input ~yes ~no =
    (* Check both arms in source lowering order before returning the result. *)
    let yes = yes () in
    let no = no () in
    if input = 0 then no else yes
end)

let admitted f =
  try Ok (f ()) with
  | Scalar.Refused (Scalar.Unsupported reason) ->
      Error (Scalar.Unsupported_entry reason)
  | Scalar.Refused Scalar.Resource_limit -> Error Scalar.visit_limit
  | Core.Resource_exhausted Core.Literal -> Error Scalar.out_of_range

let decode kind result =
  match kind with
  | Scalar.Bool_result -> Bool (result = 1)
  | Nat_result -> Nat result

let natural_calls checked ~entry =
  Constants.natural_with_calls
    ~call:(fun () args emit -> emit () args)
    () checked ~entry

(* A constant calculation has no mutable builder to roll back. Rewriting
   needs the full pass to guard each reachable head, including aliases. *)
let natural () checked ~entry =
  if Check.Hir.rewriting_active checked then natural_calls checked ~entry
  else
    try Constants.natural () checked ~entry
    with Scalar.Refused (Scalar.Unsupported _) -> natural_calls checked ~entry

let run checked ~entry =
  match Scalar.kind checked ~entry with
  | Error _ as failure -> failure
  | Ok kind ->
      admitted (fun () ->
          let reduce =
            match kind with
            | Scalar.Bool_result -> Constants.boolean
            | Nat_result -> natural
          in
          decode kind (reduce () checked ~entry))

(* Bit zero describes false and bit one true. Composition of unary Boolean
   functions can therefore fold every nested case in the admitted tree. *)
module Boolean = Scalar.Make (struct
  type t = unit
  type value = int

  let literal () n = if n = 0 then 0 else 3
  let binary () _ ~magnitude _ _ = magnitude

  let branch () input ~yes ~no =
    let yes = yes () in
    let no = no () in
    input land yes lor (3 lxor input land no)
end)

type residual =
  | Constant of value
  | Select of { if_false : value; if_true : value }

let interpret plan input =
  match plan with
  | Constant value -> value
  | Select { if_false; if_true } -> if input then if_true else if_false

type vector = Nonempty.t

let nonempty_vector = Nonempty.of_naturals
let nonempty_vector_of_string = Nonempty.of_decimal_list

let residual argument at =
  match argument with
  | Some input -> Constant (at input)
  | None ->
      let no = at false and yes = at true in
      if no = yes then Constant no else Select { if_false = no; if_true = yes }

let specialize ?vector checked ~entry ~argument =
  admitted (fun () ->
      match vector with
      | Some xs ->
          let plan = Nonempty.compile checked ~entry in
          residual argument (fun b -> Nat (Nonempty.select plan xs b))
      | None -> (
          match Scalar.definition checked entry with
          | Core.Pi (_, Core.Def domain, Core.Def result), _
            when domain = result ->
              let bits = Boolean.boolean_function () checked ~entry 2 in
              residual argument (fun b ->
                  Bool ((bits land if b then 2 else 1) <> 0))
          | _ ->
              let no, yes = Constants.indexed_function () checked ~entry in
              residual argument (fun b ->
                  let kind, word = if b then yes else no in
                  decode kind word)))

type compiled = {
  owner : Check.t;
  entry : int;
  projection : Nonempty.plan option;
  no : value;
  yes : value;
}

type session = { checked : Check.t; slots : compiled option array }

let session checked = { checked; slots = Array.make 16 None }

let publish session ~entry projection no yes =
  let program = { owner = session.checked; entry; projection; no; yes } in
  session.slots.(entry land 15) <- Some program;
  Ok program

let prepare ?vector session ~entry =
  match (vector, session.slots.(entry land 15)) with
  | Some xs, Some ({ entry = id; projection = Some plan; _ } as hit)
    when id = entry -> (
      let no = Nonempty.select plan xs false
      and yes = Nonempty.select plan xs true in
      match (hit.no, hit.yes) with
      | Nat n, Nat y when n = no && y = yes -> Ok hit
      | _ -> publish session ~entry hit.projection (Nat no) (Nat yes))
  | Some xs, _ -> (
      match admitted (fun () -> Nonempty.compile session.checked ~entry) with
      | Error _ as error -> error
      | Ok plan ->
          publish session ~entry (Some plan)
            (Nat (Nonempty.select plan xs false))
            (Nat (Nonempty.select plan xs true)))
  | None, Some ({ entry = id; projection = None; _ } as hit) when id = entry ->
      Ok hit
  | None, _ -> (
      match specialize session.checked ~entry ~argument:None with
      | Error _ as error -> error
      | Ok (Constant v) -> publish session ~entry None v v
      | Ok (Select { if_false; if_true }) ->
          publish session ~entry None if_false if_true)

let call program input = if input then program.yes else program.no
let origin program = (program.owner, program.entry)
