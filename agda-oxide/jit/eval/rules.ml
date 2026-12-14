(* The compiler owns one index while building a batch. A directory entry
   covers 64 global IDs. Only registration allocates the second level. *)
type rule = Neutral | Transport | Apply
type registration = Added | Duplicate | Out_of_range
type t = bytes array

let max_head = 65535
let max_arguments = 8
let page_bits = 6
let page_size = 1 lsl page_bits
let create () = Array.make ((max_head + 1) lsr page_bits) (Bytes.create 0)

let[@inline] available head arguments =
  head >= 0 && head <= max_head && arguments > 0 && arguments <= max_arguments

let[@inline] position head arguments =
  let row = head land (page_size - 1) in
  (row * max_arguments) + arguments - 1

let register t ~head ~arguments rule =
  let code =
    match rule with
    | Neutral -> '\001'
    | Transport when arguments = 4 -> '\002'
    | Transport | Apply -> '\000'
  in
  if code = '\000' || not (available head arguments) then Out_of_range
  else
    let page = head lsr page_bits in
    if Bytes.length t.(page) = 0 then
      t.(page) <- Bytes.make (page_size * max_arguments) '\000';
    let row = t.(page) and key = position head arguments in
    if Bytes.get row key <> '\000' then Duplicate
    else (
      Bytes.set row key code;
      Added)

let[@zero_alloc] find t ~head ~arguments =
  if not (available head arguments) then None
  else
    let row = t.(head lsr page_bits) in
    if Bytes.length row = 0 then None
    else
      match Bytes.get row (position head arguments) with
      | '\001' -> Some Neutral
      | '\002' -> Some Transport
      | _ -> None

let cubical (st : Term.t) =
  let t = create () in
  ignore (register t ~head:st.faces.path ~arguments:4 Neutral);
  ignore (register t ~head:st.faces.transport ~arguments:4 Transport);
  t
