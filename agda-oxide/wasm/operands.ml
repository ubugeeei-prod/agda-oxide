let if_else = Control.if_else
let refuse = Builder.refuse
let i32_const = Builder.i32_const
let local_get, local_tee = Builder.(local_get, local_tee)
let call = Builder.call
let local = Builder.local
let encoded = Limbs.encoded

(* {1 Expressions} *)

type context = {
  m : Builder.module_;
  indices : (int, int) Hashtbl.t;  (** Definition id to function index. *)
  slots : (int, int) Hashtbl.t;  (** Closure target to its table slot. *)
  literals : (string, int) Hashtbl.t;  (** Text literal to its global. *)
  records : (int, string array) Hashtbl.t;
  foreign : (string, string * Foreign.binding) Hashtbl.t;
      (** A binding's code to its key and form. *)
  definitions : (int, Erase.definition) Hashtbl.t;
  folds : (int * int * int, int option) Hashtbl.t;
      (** The loop function of a string fold, by definition and list tags. *)
}

let new_context m ~slots definitions =
  let by_id = Hashtbl.create 64 in
  List.iter
    (fun (d : Erase.definition) -> Hashtbl.replace by_id d.id d)
    definitions;
  {
    m;
    indices = Hashtbl.create 64;
    slots;
    literals = Hashtbl.create 16;
    records = Hashtbl.create 8;
    foreign = Hashtbl.create 8;
    definitions = by_id;
    folds = Hashtbl.create 8;
  }

let function_index ctx id =
  match Hashtbl.find_opt ctx.indices id with
  | Some n -> n
  | None -> refuse "a call outside the program"

let word_literal digits =
  match Int64.of_string_opt ("0u" ^ digits) with
  | Some n -> n
  | None -> refuse "a word literal beyond 2⁶⁴"

let text_literal ctx b text =
  match Hashtbl.find_opt ctx.literals text with
  | None -> refuse "a text literal outside the program"
  | Some global -> (
      Builder.global_get b global;
      match ctx.m.strings with
      | Builder.Js_strings -> Builder.any_of_extern b
      | Builder.Owned_strings -> ())

let literal ctx b (value : Erase.literal) =
  match value with
  | Erase.Natural digits -> Naturals.nat_literal b digits
  | Erase.Boolean value -> Builder.bool_const b value
  | Erase.Character scalar ->
      i32_const b scalar;
      Builder.box_char b
  | Erase.Text text -> text_literal ctx b text
  | Erase.Float x ->
      Builder.f64_const b x;
      Builder.box_float b
  | Erase.Word digits ->
      Builder.i64_const b (word_literal digits);
      Builder.box_word b

(* Inline fast paths over small naturals, so the common case makes no call;
   [slow] is the runtime helper for every other case. The successor of the
   value on the stack: *)
let inline_suc f b ~slow =
  let x = local f Builder.Any and v = local f Builder.I32 in
  local_tee b x;
  Builder.test b Builder.i31_heap;
  if_else b (Some Builder.Any)
    (fun () ->
      encoded b x;
      i32_const b 1;
      Builder.i32_add b;
      local_tee b v;
      i32_const b 0x40000000;
      Builder.i32_lt_u b;
      if_else b (Some Builder.Any)
        (fun () ->
          local_get b v;
          Builder.ref_i31 b)
        (fun () ->
          local_get b x;
          call b slow))
    (fun () ->
      local_get b x;
      call b slow)

(* A binary operation on the two values on the stack: [fast] when both are
   small, which may fall back to [slow] itself. *)
let inline_binary f b ~result ~slow fast =
  let x = local f Builder.Any and y = local f Builder.Any in
  Builder.local_set b y;
  Builder.local_set b x;
  Limbs.both_small b x y;
  if_else b (Some result)
    (fun () -> fast x y)
    (fun () ->
      local_get b x;
      local_get b y;
      call b slow)

let inline_add f b ~slow =
  inline_binary f b ~result:Builder.Any ~slow (fun x y ->
      let v = local f Builder.I32 in
      encoded b x;
      encoded b y;
      Builder.i32_add b;
      i32_const b 2;
      Builder.i32_sub b;
      local_tee b v;
      i32_const b 0x40000000;
      Builder.i32_lt_u b;
      if_else b (Some Builder.Any)
        (fun () ->
          local_get b v;
          Builder.ref_i31 b)
        (fun () ->
          local_get b x;
          local_get b y;
          call b slow))

let inline_compare f b ~slow compare =
  inline_binary f b ~result:Builder.I32 ~slow (fun x y ->
      encoded b x;
      encoded b y;
      compare b)
