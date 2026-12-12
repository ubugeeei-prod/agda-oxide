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

let run checked ~entry =
  match Scalar.kind checked ~entry with
  | Error _ as failure -> failure
  | Ok kind ->
      admitted (fun () ->
          let reduce =
            match kind with
            | Scalar.Bool_result -> Constants.boolean
            | Nat_result -> Constants.natural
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

let residual argument no yes =
  match argument with
  | Some input -> Constant (if input then yes else no)
  | None when no = yes -> Constant no
  | None -> Select { if_false = no; if_true = yes }

let specialize ?vector checked ~entry ~argument =
  admitted (fun () ->
      match vector with
      | Some xs -> (
          let plan = Nonempty.compile checked ~entry in
          let at b = Nat (Nonempty.select plan xs b) in
          match argument with
          | Some b -> Constant (at b)
          | None -> residual None (at false) (at true))
      | None ->
          let no, yes =
            match Scalar.definition checked entry with
            | Core.Pi (_, Core.Def domain, Core.Def result), _
              when domain = result ->
                let bits = Boolean.boolean_function () checked ~entry 2 in
                (Bool (bits land 1 <> 0), Bool (bits land 2 <> 0))
            | _ ->
                let no, yes = Constants.indexed_function () checked ~entry in
                (decode (fst no) (snd no), decode (fst yes) (snd yes))
          in
          residual argument no yes)

type implementation =
  | Immediate of value
  | Interpreted of residual
  | Native of { code : Word_select.t; no : value; yes : value }
  | Projected of { plan : Nonempty.plan; no : value; yes : value }

(* Each cache belongs to a single checked snapshot. Published entries are
   self-contained: instructions embed only immediates, never HIR pointers. *)
type compiled = {
  owner : Check.t;
  entry : int;
  implementation : implementation;
}

type session = { checked : Check.t; slots : compiled option array }

let session checked = { checked; slots = Array.make 16 None }

let publish session ~entry implementation =
  let program = { owner = session.checked; entry; implementation } in
  session.slots.(entry land 15) <- Some program;
  Ok program

let scalar_implementation = function
  | Constant value -> Immediate value
  | Select { if_false; if_true } as plan -> (
      let word = function Bool b -> Bool.to_int b | Nat n -> n in
      match
        Word_select.compile ~if_false:(word if_false) ~if_true:(word if_true)
      with
      | Some code -> Native { code; no = if_false; yes = if_true }
      | None -> Interpreted plan)

let prepare ?vector session ~entry =
  match (vector, session.slots.(entry land 15)) with
  | Some xs, Some ({ entry = id; implementation = Projected p; _ } as hit)
    when id = entry -> (
      let no = Nonempty.select p.plan xs false
      and yes = Nonempty.select p.plan xs true in
      match (p.no, p.yes) with
      | Nat n, Nat y when n = no && y = yes -> Ok hit
      | _ ->
          publish session ~entry
            (Projected { plan = p.plan; no = Nat no; yes = Nat yes }))
  | Some xs, _ -> (
      match admitted (fun () -> Nonempty.compile session.checked ~entry) with
      | Error _ as error -> error
      | Ok plan ->
          publish session ~entry
            (Projected
               {
                 plan;
                 no = Nat (Nonempty.select plan xs false);
                 yes = Nat (Nonempty.select plan xs true);
               }))
  | ( None,
      Some
        ({
           entry = id;
           implementation = Immediate _ | Interpreted _ | Native _;
           _;
         } as hit) )
    when id = entry ->
      Ok hit
  | None, _ -> (
      match specialize session.checked ~entry ~argument:None with
      | Error _ as error -> error
      | Ok plan -> publish session ~entry (scalar_implementation plan))

let call program input =
  match program.implementation with
  | Immediate value -> value
  | Projected p -> if input then p.yes else p.no
  | Interpreted plan -> interpret plan input
  | Native { code; no; yes } -> (
      let word = Word_select.call code input in
      match if input then yes else no with
      | Bool _ -> Bool (word = 1)
      | Nat _ -> Nat word)

let origin program = (program.owner, program.entry)
