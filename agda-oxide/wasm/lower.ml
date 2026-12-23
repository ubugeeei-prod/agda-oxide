let refuse = Builder.refuse
let i31_heap = Builder.i31_heap
let i32_const = Builder.i32_const
let local_get, local_set = Builder.(local_get, local_set)
let call, test = Builder.(call, test)
let if_ = Builder.if_
let else_, end_, unreachable = Builder.(else_, end_, unreachable)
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
  if_ b (Some Builder.I32);
  encoded b s;
  i32_const b (n + 2);
  i32_eq b;
  else_ b;
  i32_const b 0;
  end_ b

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
  if_ b (Some Builder.Any);
  encoded b s;
  i32_const b 1;
  Builder.i32_sub b;
  Builder.ref_i31 b;
  else_ b;
  local_get b s;
  call b (Naturals.nat_pred ctx.m);
  end_ b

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
      if_ b (Some Builder.Any);
      local_get b s;
      data_field b (field_position field);
      else_ b;
      Builder.ref_null_any b;
      end_ b;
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
  | Erase.Constant id | Erase.Call (id, []) -> call b (function_index ctx id)
  | Erase.Call
      ( id,
        (Erase.Primitive (Erase.String_to_list { nil; cons }, [ text ]) :: rest
         as args) ) -> (
      match fold ctx ~nil ~cons id with
      | Some index ->
          List.iter (expr ctx f) (text :: rest);
          call b index
      | None ->
          List.iter (expr ctx f) args;
          call b (function_index ctx id))
  | Erase.Call (id, args) ->
      List.iter (expr ctx f) args;
      call b (function_index ctx id)
  | Erase.Construct (Erase.Natural_zero, _) -> Naturals.nat_zero b
  | Erase.Construct (Erase.Natural_suc, [ x ]) ->
      expr ctx f x;
      Operands.inline_suc f b ~slow:(Naturals.nat_suc ctx.m)
  | Erase.Construct (Erase.Boolean_constructor value, _) ->
      Builder.bool_const b value
  | Erase.Construct (Erase.Tagged { datatype; tag; _ }, args) ->
      Builder.construct_fields b ~datatype ~tag ~arity:(List.length args)
        (fun () -> List.iter (expr ctx f) args)
  | Erase.Construct (Erase.Record { datatype; names }, args) ->
      Hashtbl.replace ctx.records datatype names;
      Builder.construct_fields b ~datatype ~tag:0 ~arity:(List.length args)
        (fun () -> List.iter (expr ctx f) args)
  | Erase.Construct (Erase.Natural_suc, _) -> refuse "a successor arity"
  | Erase.Field (record, index, _) ->
      expr ctx f record;
      data_field b index
  | Erase.If (condition, yes, no, _) ->
      expr ctx f condition;
      i32_of_bool b;
      if_ b (Some Builder.Any);
      expr ctx f yes;
      else_ b;
      expr ctx f no;
      end_ b
  | Erase.Primitive (Erase.Force, [ x; fn ]) ->
      let value = local f Builder.Any in
      expr ctx f x;
      local_set b value;
      expr ctx f fn;
      local_get b value;
      call b ctx.m.apply
  | Erase.Primitive (op, args) ->
      let operation = Primitives.operation ctx f op in
      if operation.unary && List.length args <> 1 then
        refuse "a primitive arity";
      List.iter
        (fun argument ->
          expr ctx f argument;
          operation.unbox b)
        args;
      operation.compute ()
  | Erase.Closure (id, captured) ->
      (* A closure is its table slot and the values it captured. *)
      (match Hashtbl.find_opt ctx.slots id with
      | Some slot -> i32_const b slot
      | None -> refuse "a closure outside the program");
      List.iter (expr ctx f) captured;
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
          if_ b None;
          stmt ctx f (inside_block place) body;
          end_ b)
        arms;
      stmt ctx f place default
  | Erase.Switch { scrutinee; kind; arms; default; _ } ->
      switch ctx f place (ir_local f scrutinee) kind arms default

(* A self tail call evaluates every argument before it assigns any
   parameter. *)
and again ctx f place args =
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

and switch ctx f place s kind arms default =
  let b = f.code in
  let fallback = Option.value default ~default:Erase.Unreachable in
  let find tag = List.find_opt (fun (arm : Erase.arm) -> arm.tag = tag) arms in
  let body = function
    | Some (arm : Erase.arm) -> stmt ctx f (inside_block place) arm.body
    | None -> stmt ctx f (inside_block place) fallback
  in
  match kind with
  | Erase.Natural_switch ->
      equals_small b s 0;
      if_ b None;
      body (find 0);
      else_ b;
      let successor = find 1 in
      Option.iter
        (fun (arm : Erase.arm) ->
          List.iter
            (fun (index, _) ->
              predecessor ctx b s;
              local_set b (ir_local f index))
            arm.binds)
        successor;
      body successor;
      end_ b;
      unreachable b
  | Erase.Boolean_switch ->
      local_get b s;
      i32_of_bool b;
      if_ b None;
      body (find 1);
      else_ b;
      body (find 0);
      end_ b;
      unreachable b
  | Erase.Record_split -> (
      match arms with
      | [ arm ] ->
          bind_record_fields f s arm;
          stmt ctx f place arm.body
      | _ -> stmt ctx f place fallback)
  | Erase.Tagged_switch -> (
      match (arms, default) with
      | [ arm ], None ->
          bind_fields_or_erased f s arm;
          stmt ctx f place arm.body
      | _ ->
          List.iter
            (fun (arm : Erase.arm) ->
              local_get b s;
              Builder.data_tag b;
              i32_const b arm.tag;
              i32_eq b;
              if_ b None;
              bind_fields f s arm;
              stmt ctx f (inside_block place) arm.body;
              end_ b)
            arms;
          stmt ctx f place fallback)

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
  if_ b None;
  stmt ctx f { parameters; depth = 1 } shape.on_nil;
  end_ b;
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
  end_ b;
  unreachable b
