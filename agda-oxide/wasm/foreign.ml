let if_else = Control.if_else
let fields_type = Builder.fields_type
let ref_null_any = Builder.ref_null_any
let i32_const = Builder.i32_const
let local_get = Builder.local_get
let call, cast = Builder.(call, cast)

(* {1 Foreign bindings}

   A postulate's [{-# COMPILE WASM name = binding #-}] is one of:

   - [identity], an upcast of one argument;
   - [pure] and [bind] of the host effect [JS A];
   - [erased], a value no code inspects;
   - [new-ref], [get-ref] and [set-ref], effects over a mutable cell of one
     value, after one erased type argument, kept in Wasm;
   - [action KINDS -> RESULT | CODE] or [call KINDS -> RESULT | CODE], a
     JavaScript function [CODE] imported from the module [ffi], over the
     arguments that are not [erased]. An [action] returns an effect that
     calls it when it runs; a [call] calls it when the postulate is
     saturated.

   An effect [JS A] is a closure that runs when it is applied to one
   ignored argument, as the JavaScript backend's thunks run when called.
   Every argument arrives curried, types as [erased]. The kinds say how a
   value crosses: [any] as it is (strings under [Js_strings], host
   objects), [nat] as an [i64] (a [bigint]), [bool] as an [i32], [float] as
   an [f64], [maybe] as [null] or the value, [callback] as a closure the
   host runs through the exports [__apply] and [__run]. The result [unit]
   returns nothing. *)

type kind =
  | K_erased
  | K_any
  | K_nat
  | K_bool
  | K_float
  | K_maybe
  | K_callback
  | K_unit

type binding =
  | Identity
  | Pure
  | Bind
  | Erased_binding
  | Ref_new
  | Ref_get
  | Ref_set
  | Host of {
      action : bool;
      params : kind list;
      result : kind;
      code : string;
      import : int;
    }

let kind_of_word ~result word =
  match word with
  | "erased" when not result -> K_erased
  | "any" -> K_any
  | "nat" -> K_nat
  | "bool" -> K_bool
  | "float" -> K_float
  | "maybe" -> K_maybe
  | "callback" when not result -> K_callback
  | "unit" when result -> K_unit
  | _ -> Builder.refuse ("the COMPILE WASM kind " ^ word)

let words text = String.split_on_char ' ' text |> List.filter (fun w -> w <> "")

let kind_type = function
  | K_nat -> Some Builder.I64
  | K_bool -> Some Builder.I32
  | K_float -> Some Builder.F64
  | K_unit | K_erased -> None
  | K_any | K_maybe | K_callback -> Some Builder.Any

let host_signature params result =
  ( List.filter_map kind_type params,
    match kind_type result with Some t -> [ t ] | None -> [] )

let split_at separator text =
  let n = String.length separator in
  let rec find i =
    if i + n > String.length text then None
    else if String.sub text i n = separator then
      Some
        ( String.sub text 0 i,
          String.sub text (i + n) (String.length text - i - n) )
    else find (i + 1)
  in
  find 0

(* Parse [action KINDS -> RESULT | CODE] or [call KINDS -> RESULT | CODE] and
   import the function from the module [ffi] under [key]. *)
let host_function m ~key text =
  let refused () = Builder.refuse ("the COMPILE WASM binding " ^ text) in
  let split separator text =
    match split_at separator text with
    | Some parts -> parts
    | None -> refused ()
  in
  let signature, code = split " | " text in
  let before, after = split "->" signature in
  match (words before, words after) with
  | (("action" | "call") as form) :: params, [ result ] ->
      let params = List.map (kind_of_word ~result:false) params in
      let result = kind_of_word ~result:true result in
      let parameter_types, result_types = host_signature params result in
      let import =
        Builder.import_function m ~module_name:"ffi" ~field:key parameter_types
          result_types
      in
      let action = form = "action" in
      Host { action; params; result; code = String.trim code; import }
  | _ -> refused ()

let bind m ~key code =
  match String.trim code with
  | "identity" -> Identity
  | "pure" -> Pure
  | "bind" -> Bind
  | "erased" -> Erased_binding
  | "new-ref" -> Ref_new
  | "get-ref" -> Ref_get
  | "set-ref" -> Ref_set
  | text -> host_function m ~key text

let arity = function
  | Identity -> 1
  | Pure -> 2
  | Bind -> 4
  | Erased_binding -> 0
  | Ref_new | Ref_get -> 2
  | Ref_set -> 3
  | Host { params; _ } -> List.length params

(* {1 Host calls} *)

(* The value on the stack as the host takes it. *)
let to_host m f b = function
  | K_erased | K_unit | K_any | K_callback -> ()
  | K_nat -> call b (Naturals.nat_to_host m)
  | K_bool -> Builder.i32_of_bool b
  | K_float -> Builder.unbox_float b
  | K_maybe ->
      (* [just] is constructor 0 of the builtin [Maybe]. *)
      let value = Builder.local f Builder.Any in
      Builder.local_tee b value;
      Builder.data_tag b;
      Builder.i32_eqz b;
      if_else b (Some Builder.Any)
        (fun () ->
          local_get b value;
          Builder.data_field b 0)
        (fun () -> ref_null_any b)

(* The host's result as a value. *)
let of_host m f b = function
  | K_any | K_callback | K_erased -> ()
  | K_unit -> ref_null_any b
  | K_nat -> call b (Limbs.nat_of_u64 m)
  | K_bool -> Builder.bool_of_i32 b
  | K_float -> Builder.box_float b
  | K_maybe ->
      let maybe =
        Builder.construct_fields b ~datatype:Builder.primitive_datatype
      in
      let value = Builder.local f Builder.Any in
      Builder.local_tee b value;
      Builder.ref_is_null b;
      if_else b (Some Builder.Any)
        (fun () -> maybe ~tag:1 ~arity:0 ignore)
        (fun () -> maybe ~tag:0 ~arity:1 (fun () -> local_get b value))

(* Call the host function with the arguments that [arg] leaves. *)
let invoke m f b ~params ~result ~import ~arg =
  List.iteri
    (fun i kind ->
      match kind with
      | K_erased | K_unit -> ()
      | _ ->
          arg i;
          to_host m f b kind)
    params;
  call b import;
  of_host m f b result

(* {1 Closures of runtime functions} *)

(* A closure of a slot function over values that [push] leaves. *)
let closure_of b ~slot ~count push =
  i32_const b slot;
  push ();
  Builder.array_new_fixed b fields_type count;
  Builder.struct_new b Builder.closure_type

let captured b index =
  local_get b 0;
  cast b fields_type;
  i32_const b index;
  Builder.array_get b fields_type

(* A function of a closure's captured values and its argument, with a table
   slot, emitted once per key. *)
let slot_function m key body =
  let index =
    Builder.helper m key [ Builder.Any; Builder.Any ] [ Builder.Any ] body
  in
  match Hashtbl.find_opt m.named_globals ("slot " ^ key) with
  | Some slot -> slot
  | None ->
      let slot = Builder.add_slot m index in
      Hashtbl.replace m.named_globals ("slot " ^ key) slot;
      slot

(* The effect named [name]: a closure that captures the [arguments] of the
   binding and executes [body] when it runs. *)
let effect_of m b name ~arg ~arguments body =
  let slot = slot_function m ("run " ^ name) body in
  closure_of b ~slot ~count:(List.length arguments) (fun () ->
      List.iter arg arguments)

(* The only field of the cell that the effect captured first. *)
let cell_field b =
  captured b 0;
  cast b fields_type;
  i32_const b 0

(* {1 Bindings as values} *)

(* The value of a saturated binding over the arguments [arg] leaves. *)
let saturated m f b ~key binding ~arg =
  match binding with
  | Identity -> arg 0
  | Erased_binding -> ref_null_any b
  | Pure -> effect_of m b "pure" ~arg ~arguments:[ 1 ] (fun _ b -> captured b 0)
  | Bind ->
      effect_of m b "bind" ~arg ~arguments:[ 2; 3 ] (fun _ b ->
          captured b 1;
          captured b 0;
          ref_null_any b;
          call b m.apply;
          call b m.apply;
          ref_null_any b;
          call b m.apply)
  | Ref_new ->
      (* A cell is a one-element field array. *)
      effect_of m b "new-ref" ~arg ~arguments:[ 1 ] (fun _ b ->
          captured b 0;
          Builder.array_new_fixed b fields_type 1)
  | Ref_get ->
      effect_of m b "get-ref" ~arg ~arguments:[ 1 ] (fun _ b ->
          cell_field b;
          Builder.array_get b fields_type)
  | Ref_set ->
      effect_of m b "set-ref" ~arg ~arguments:[ 1; 2 ] (fun _ b ->
          cell_field b;
          captured b 1;
          Builder.array_set b fields_type;
          ref_null_any b)
  | Host { action = false; params; result; import; _ } ->
      invoke m f b ~params ~result ~import ~arg
  | Host { action = true; params; result; import; _ } ->
      let arguments = List.mapi (fun i _ -> i) params in
      effect_of m b key ~arg ~arguments (fun f b ->
          invoke m f b ~params ~result ~import ~arg:(captured b))

(* A binding's value: curried closures that collect its arguments, or the
   saturated value when it takes none. *)
let foreign_value m f b ~key binding =
  let n = arity binding in
  let rec partial k =
    slot_function m (Printf.sprintf "partial %d %s" k key) (fun f b ->
        let arg i = if i < k then captured b i else local_get b 1 in
        if k + 1 < n then
          closure_of b
            ~slot:(partial (k + 1))
            ~count:(k + 1)
            (fun () ->
              for i = 0 to k do
                arg i
              done)
        else saturated m f b ~key binding ~arg)
  in
  if n = 0 then saturated m f b ~key binding ~arg:(fun _ -> ())
  else closure_of b ~slot:(partial 0) ~count:0 ignore
