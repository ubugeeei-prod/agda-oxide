let if_else, when_ = Control.(if_else, when_)
let refuse = Builder.refuse
let i31_heap = Builder.i31_heap
let i32_const = Builder.i32_const
let local_get, local_set = Builder.(local_get, local_set)
let call, test = Builder.(call, test)
let unreachable = Builder.unreachable
let i32_eq = Builder.i32_eq
let local, ir_local = Builder.(local, ir_local)
let i32_of_bool = Builder.i32_of_bool
let data_field = Builder.data_field
let encoded = Limbs.encoded
let function_index = Operands.function_index

(* Where a statement stands in its function. *)
type place = {
  parameters : int list;  (** The Wasm locals a self tail call assigns. *)
  depth : int;  (** The blocks between the statement and the loop. *)
}

let inside_block place = { place with depth = place.depth + 1 }

(* {1 Scrutinees}

   Tests and projections of the value in the local [s]. *)

(* Only the small natural [n] equals [n]. *)
let equals_small b s n =
  local_get b s;
  test b i31_heap;
  if_else b (Some Builder.I32)
    (fun () ->
      encoded b s;
      i32_const b (n + 2);
      i32_eq b)
    (fun () -> i32_const b 0)

let equals_literal (ctx : Operands.context) b s (value : Erase.literal) =
  match value with
  | Erase.Natural digits -> (
      match int_of_string_opt digits with
      | Some n when n < Limbs.small_limit -> equals_small b s n
      | _ ->
          local_get b s;
          Naturals.nat_literal b digits;
          call b (Naturals.nat_equal ctx.m))
  | Erase.Boolean value ->
      local_get b s;
      i32_of_bool b;
      i32_const b (Bool.to_int value);
      i32_eq b
  | Erase.Character scalar ->
      local_get b s;
      Builder.unbox_char b;
      i32_const b scalar;
      i32_eq b
  | Erase.Word digits ->
      local_get b s;
      Builder.unbox_word b;
      Builder.i64_const b (Operands.word_literal digits);
      Builder.i64_eq b
  | Erase.Text text ->
      local_get b s;
      Operands.text_literal ctx b text;
      call b (Strings.string_equal ctx.m)
  | Erase.Float _ -> refuse "a float literal pattern"

let predecessor (ctx : Operands.context) b s =
  local_get b s;
  test b i31_heap;
  if_else b (Some Builder.Any)
    (fun () ->
      encoded b s;
      i32_const b 1;
      Builder.i32_sub b;
      Builder.ref_i31 b)
    (fun () ->
      local_get b s;
      call b (Naturals.nat_pred ctx.m))

(* A constructor's fields are named f0, f1, …. *)
let field_position field =
  int_of_string (String.sub field 1 (String.length field - 1))

let bind_fields (f : Builder.fn) s (arm : Erase.arm) =
  List.iter
    (fun (index, field) ->
      local_get f.code s;
      data_field f.code (field_position field);
      local_set f.code (ir_local f index))
    arm.binds

(* A record split binds every retained field in order. *)
let bind_record_fields (f : Builder.fn) s (arm : Erase.arm) =
  List.iteri
    (fun position (index, _) ->
      local_get f.code s;
      data_field f.code position;
      local_set f.code (ir_local f index))
    arm.binds

(* The only possible constructor may stand for an erased value, as in a
   split on an erased proof such as [refl]. Its fields are erased too. *)
let bind_fields_or_erased (f : Builder.fn) s (arm : Erase.arm) =
  let b = f.code in
  List.iter
    (fun (index, field) ->
      local_get b s;
      test b Builder.data_type;
      if_else b (Some Builder.Any)
        (fun () ->
          local_get b s;
          data_field b (field_position field))
        (fun () -> Builder.ref_null_any b);
      local_set b (ir_local f index))
    arm.binds

(* {1 Expressions and statements}

   They are one group, because a call of a string fold emits its loop. *)

let rec expr (ctx : Operands.context) (f : Builder.fn) (e : Erase.expr) =
  let b = f.code in
  match e with
  | Erase.Local index -> local_get b (ir_local f index)
  | Erase.Erased -> Builder.ref_null_any b
  | Erase.Literal value -> Operands.literal ctx b value
  | Erase.Constant id -> call b (function_index ctx id)
  | Erase.Call (id, args) -> call_definition ctx f id args
  | Erase.Construct (shape, args) -> construct ctx f shape args
  | Erase.Field (record, index, _) ->
      expr ctx f record;
      data_field b index
  | Erase.If (condition, yes, no, _) ->
      expr ctx f condition;
      i32_of_bool b;
      if_else b (Some Builder.Any)
        (fun () -> expr ctx f yes)
        (fun () -> expr ctx f no)
  | Erase.Primitive (op, args) -> primitive ctx f op args
  | Erase.Closure (id, captured) ->
      (* A closure is its table slot and the values it captured. *)
      (match Hashtbl.find_opt ctx.slots id with
      | Some slot -> i32_const b slot
      | None -> refuse "a closure outside the program");
      exprs ctx f captured;
      Builder.array_new_fixed b Builder.fields_type (List.length captured);
      Builder.struct_new b Builder.closure_type
  | Erase.Apply (fn, args) ->
      expr ctx f fn;
      List.iter
        (fun argument ->
          expr ctx f argument;
          call b ctx.m.apply)
        args
  | Erase.Lambda _ -> refuse "an unlifted lambda"
  | Erase.Foreign code -> (
      match Hashtbl.find_opt ctx.foreign code with
      | Some (key, binding) -> Foreign.foreign_value ctx.m f b ~key binding
      | None -> refuse "a foreign binding outside the program")
  | Erase.Lazy_record _ -> refuse "a coinductive record"

and exprs ctx f args = List.iter (expr ctx f) args

(* A fold over the characters of a string calls its loop on the string. *)
and call_definition ctx (f : Builder.fn) id args =
  let b = f.code in
  let fused =
    match args with
    | Erase.Primitive (Erase.String_to_list { nil; cons }, [ text ]) :: rest ->
        fold ctx ~nil ~cons id
        |> Option.map (fun index -> (index, text :: rest))
    | _ -> None
  in
  match fused with
  | Some (index, args) ->
      exprs ctx f args;
      call b index
  | None ->
      exprs ctx f args;
      call b (function_index ctx id)

and construct ctx (f : Builder.fn) (shape : Erase.shape) args =
  let b = f.code in
  let fields ~datatype ~tag =
    Builder.construct_fields b ~datatype ~tag ~arity:(List.length args)
      (fun () -> exprs ctx f args)
  in
  match (shape, args) with
  | Erase.Natural_zero, _ -> Naturals.nat_zero b
  | Erase.Natural_suc, [ x ] ->
      expr ctx f x;
      Operands.inline_suc f b ~slow:(Naturals.nat_suc ctx.m)
  | Erase.Natural_suc, _ -> refuse "a successor arity"
  | Erase.Boolean_constructor value, _ -> Builder.bool_const b value
  | Erase.Tagged { datatype; tag; _ }, _ -> fields ~datatype ~tag
  | Erase.Record { datatype; names }, _ ->
      Hashtbl.replace ctx.records datatype names;
      fields ~datatype ~tag:0

and primitive ctx (f : Builder.fn) (op : Erase.primitive) args =
  let b = f.code in
  match (op, args) with
  | Erase.Force, [ x; fn ] ->
      let value = local f Builder.Any in
      expr ctx f x;
      local_set b value;
      expr ctx f fn;
      local_get b value;
      call b ctx.m.apply
  | _ ->
      let operation = Primitives.operation ctx f op in
      if operation.unary && List.length args <> 1 then
        refuse "a primitive arity";
      List.iter
        (fun argument ->
          expr ctx f argument;
          operation.unbox b)
        args;
      operation.compute ()

(* Statements leave a function by [return], so every arm ends there and a
   fall-through is unreachable. *)
and stmt (ctx : Operands.context) (f : Builder.fn) place (s : Erase.stmt) =
  let b = f.code in
  match s with
  | Erase.Return e ->
      expr ctx f e;
      Builder.return_ b
  | Erase.Let (index, e, rest) ->
      expr ctx f e;
      local_set b (ir_local f index);
      stmt ctx f place rest
  | Erase.Unreachable -> unreachable b
  | Erase.Again args -> again ctx f place args
  | Erase.Literal_switch { scrutinee; arms; default } ->
      let s = ir_local f scrutinee in
      List.iter
        (fun (value, body) ->
          equals_literal ctx b s value;
          when_ b (fun () -> stmt ctx f (inside_block place) body))
        arms;
      stmt ctx f place default
  | Erase.Switch { scrutinee; kind; arms; default; _ } -> (
      let s = ir_local f scrutinee in
      let fallback = Option.value default ~default:Erase.Unreachable in
      match (kind, arms) with
      | Erase.Natural_switch, _ -> natural_switch ctx f place s arms ~fallback
      | Erase.Boolean_switch, _ -> boolean_switch ctx f place s arms ~fallback
      | Erase.Record_split, [ arm ] ->
          bind_record_fields f s arm;
          stmt ctx f place arm.body
      | Erase.Record_split, _ -> stmt ctx f place fallback
      | Erase.Tagged_switch, [ arm ] when Option.is_none default ->
          bind_fields_or_erased f s arm;
          stmt ctx f place arm.body
      | Erase.Tagged_switch, _ -> tagged_switch ctx f place s arms ~fallback)

(* A self tail call evaluates every argument before it assigns any
   parameter. *)
and again ctx (f : Builder.fn) place args =
  let b = f.code in
  let assign args parameters =
    let temporaries = List.map (fun _ -> local f Builder.Any) args in
    List.iter2
      (fun argument temporary ->
        expr ctx f argument;
        local_set b temporary)
      args temporaries;
    List.iter2
      (fun temporary parameter ->
        local_get b temporary;
        local_set b parameter)
      temporaries parameters
  in
  (match (f.fused, args) with
  | Some list, Erase.Local first :: rest when first = list.tail ->
      (* The rest of the list is the string after the current code point. *)
      assign rest (List.tl place.parameters);
      local_get b list.index;
      local_get b list.width;
      Builder.i32_add b;
      local_set b list.index
  | _ -> assign args place.parameters);
  Builder.br b place.depth

(* Two arms on the Boolean that the stack holds: the constructors [yes] and
   [no]. [bind] stores the fields of the arm taken. *)
and two_way ctx (f : Builder.fn) place arms ~fallback ~yes ~no bind =
  let b = f.code in
  let branch tag () =
    match List.find_opt (fun (arm : Erase.arm) -> arm.tag = tag) arms with
    | Some arm ->
        bind arm;
        stmt ctx f (inside_block place) arm.body
    | None -> stmt ctx f (inside_block place) fallback
  in
  if_else b None (branch yes) (branch no);
  unreachable b

and natural_switch ctx (f : Builder.fn) place s arms ~fallback =
  let b = f.code in
  equals_small b s 0;
  (* Only the successor binds a field, its predecessor. *)
  two_way ctx f place arms ~fallback ~yes:0 ~no:1 (fun arm ->
      if arm.tag = 1 then
        List.iter
          (fun (index, _) ->
            predecessor ctx b s;
            local_set b (ir_local f index))
          arm.binds)

and boolean_switch ctx (f : Builder.fn) place s arms ~fallback =
  local_get f.code s;
  i32_of_bool f.code;
  two_way ctx f place arms ~fallback ~yes:1 ~no:0 ignore

and tagged_switch ctx (f : Builder.fn) place s arms ~fallback =
  let b = f.code in
  List.iter
    (fun (arm : Erase.arm) ->
      local_get b s;
      Builder.data_tag b;
      i32_const b arm.tag;
      i32_eq b;
      when_ b (fun () ->
          bind_fields f s arm;
          stmt ctx f (inside_block place) arm.body))
    arms;
  stmt ctx f place fallback

(* Decision 1362's string-fold fusion: a fold over [primStringToList s]
   becomes a loop over the code points of [s], with no list built. The loop
   takes the string and the fold's other parameters. *)
and fold (ctx : Operands.context) ~nil ~cons id =
  match Hashtbl.find_opt ctx.folds (id, nil, cons) with
  | Some found -> found
  | None ->
      let found =
        Option.bind (Hashtbl.find_opt ctx.definitions id)
          (fun (d : Erase.definition) ->
            Erase.string_fold ~nil ~cons d
            |> Option.map (fun shape ->
                   Builder.helper ctx.m
                     (Printf.sprintf "fold %d %d %d" id nil cons)
                     (List.map (fun _ -> Builder.Any) d.parameters)
                     [ Builder.Any ]
                     (fun f _ -> fold_loop ctx f d shape)))
      in
      Hashtbl.replace ctx.folds (id, nil, cons) found;
      found

and fold_loop ctx f (d : Erase.definition) (shape : Erase.string_fold) =
  let b = f.code in
  let parameters = List.mapi (fun n _ -> n) d.parameters in
  (* The first parameter holds the string, not the list it stood for. *)
  List.iteri
    (fun n index -> Hashtbl.replace f.ir index (n + 1))
    (List.tl d.parameters);
  let index = local f Builder.I32 in
  let width = local f Builder.I32 in
  let code = local f Builder.I32 in
  let length = local f Builder.I32 in
  local_get b 0;
  call b (Strings.string_length ctx.m);
  local_set b length;
  Builder.loop b;
  local_get b index;
  local_get b length;
  Builder.i32_ge_u b;
  when_ b (fun () -> stmt ctx f { parameters; depth = 1 } shape.on_nil);
  Strings.decode ctx.m b ~string:0 ~index ~length ~code ~width;
  Option.iter
    (fun head ->
      local_get b code;
      Builder.box_char b;
      local_set b (ir_local f head))
    shape.head;
  f.fused <- Some { tail = shape.tail; index; width };
  stmt ctx f { parameters; depth = 0 } shape.on_cons;
  f.fused <- None;
  Builder.end_ b;
  unreachable b
