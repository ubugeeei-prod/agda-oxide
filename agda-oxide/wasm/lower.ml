let refuse = Builder.refuse
let byte = Builder.byte
let i31_heap = Builder.i31_heap
let i32_const, f64_const = Builder.(i32_const, f64_const)
let local_get, local_set = Builder.(local_get, local_set)
let local_tee = Builder.local_tee
let call, test = Builder.(call, test)
let if_ = Builder.if_
let else_, end_, unreachable = Builder.(else_, end_, unreachable)
let i32_eq = Builder.i32_eq
let i32_and = Builder.i32_and
let local, ir_local = Builder.(local, ir_local)
let bool_of_i32, i32_of_bool = Builder.(bool_of_i32, i32_of_bool)
let box_char, unbox_char = Builder.(box_char, unbox_char)
let box_float, unbox_float = Builder.(box_float, unbox_float)
let data_field = Builder.data_field
let encoded = Limbs.encoded
let function_index = Operands.function_index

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
  | Erase.Primitive (op, args) -> primitive ctx f op args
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
          call b ctx.apply)
        args
  | Erase.Lambda _ -> refuse "an unlifted lambda"
  | Erase.Foreign code -> (
      match Hashtbl.find_opt ctx.foreign code with
      | Some (key, binding) -> Foreign.foreign_value ctx.m f b ~key binding
      | None -> refuse "a foreign binding outside the program")
  | Erase.Lazy_record _ -> refuse "a coinductive record"

and primitive (ctx : Operands.context) (f : Builder.fn) op args =
  let b = f.code and m = ctx.m in
  let each unbox =
    List.iter
      (fun a ->
        expr ctx f a;
        unbox b)
      args
  in
  let naturals () = each ignore in
  let floats () = each unbox_float in
  let strings () = each ignore in
  let one () =
    match args with [ a ] -> expr ctx f a | _ -> refuse "a primitive arity"
  in
  match (op : Erase.primitive) with
  | Erase.Nat_add ->
      naturals ();
      Operands.inline_add f b ~slow:(Naturals.nat_add m)
  | Erase.Nat_sub ->
      naturals ();
      call b (Naturals.nat_monus m)
  | Erase.Nat_mul ->
      naturals ();
      call b (Naturals.nat_mul m)
  | Erase.Nat_equal ->
      naturals ();
      Operands.inline_compare f b ~slow:(Naturals.nat_equal m) i32_eq;
      bool_of_i32 b
  | Erase.Nat_less ->
      naturals ();
      Operands.inline_compare f b ~slow:(Naturals.nat_less m) Builder.i32_lt_u;
      bool_of_i32 b
  | Erase.Nat_div_helper | Erase.Nat_mod_helper ->
      naturals ();
      call b (Naturals.nat_div_mod m ~div:(op = Erase.Nat_div_helper))
  | Erase.Char_to_nat ->
      (* A code point is always a small natural. *)
      one ();
      unbox_char b;
      i32_const b 2;
      Builder.i32_add b;
      Builder.ref_i31 b
  | Erase.Nat_to_char ->
      (* Code points beyond U+10FFFF wrap and surrogates become U+FFFD. *)
      let code = local f Builder.I32 in
      one ();
      call b (Naturals.nat_mod_small m 1114112);
      local_set b code;
      local_get b code;
      i32_const b 0xfffff800;
      i32_and b;
      i32_const b 0xd800;
      i32_eq b;
      if_ b (Some Builder.I32);
      i32_const b 0xfffd;
      else_ b;
      local_get b code;
      end_ b;
      box_char b
  | Erase.Char_equal ->
      each unbox_char;
      i32_eq b;
      bool_of_i32 b
  | Erase.Char_property name ->
      one ();
      unbox_char b;
      Characters.char_property m b name;
      bool_of_i32 b
  | Erase.Char_upper | Erase.Char_lower ->
      one ();
      unbox_char b;
      call b
        (Characters.mapped m
           (if op = Erase.Char_upper then "toUpper" else "toLower"));
      box_char b
  | Erase.Show_char ->
      one ();
      call b (Formatting.show_char m)
  | Erase.Show_string ->
      one ();
      call b (Formatting.show_string m)
  | Erase.Show_nat ->
      one ();
      call b (Formatting.show_nat m)
  | Erase.Show_int { positive } ->
      one ();
      call b (Formatting.show_int m ~positive)
  | Erase.String_to_list { nil; cons } ->
      one ();
      call b (Formatting.to_list m ~nil ~cons)
  | Erase.String_from_list { cons; _ } ->
      one ();
      call b (Formatting.from_list m ~cons)
  | Erase.String_uncons { nothing; just; pair } ->
      Hashtbl.replace ctx.records Builder.pair_datatype pair;
      one ();
      call b (Formatting.uncons m ~nothing ~just)
  | Erase.String_append ->
      strings ();
      call b (Strings.string_append m)
  | Erase.String_equal ->
      strings ();
      call b (Strings.string_equal m);
      bool_of_i32 b
  | Erase.Float_equal | Erase.Float_less | Erase.Float_le ->
      floats ();
      byte b
        (match op with
        | Erase.Float_equal -> 0x61
        | Erase.Float_less -> 0x63
        | _ -> 0x65);
      bool_of_i32 b
  | Erase.Float_infinite ->
      one ();
      unbox_float b;
      byte b 0x99 (* f64.abs *);
      f64_const b Float.infinity;
      byte b 0x61;
      bool_of_i32 b
  | Erase.Float_nan ->
      let x = local f Builder.F64 in
      one ();
      unbox_float b;
      local_tee b x;
      local_get b x;
      byte b 0x62 (* f64.ne *);
      bool_of_i32 b
  | Erase.Float_negative_zero ->
      let x = local f Builder.F64 in
      one ();
      unbox_float b;
      local_tee b x;
      f64_const b 0.;
      byte b 0x61;
      local_get b x;
      byte b 0xbd (* i64.reinterpret_f64 *);
      Builder.i64_const b 0L;
      Builder.i64_lt_s b;
      i32_and b;
      bool_of_i32 b
  | Erase.Float_safe_integer ->
      (* Number.isSafeInteger: integral and at most 2⁵³ - 1 in magnitude. *)
      let x = local f Builder.F64 in
      one ();
      unbox_float b;
      local_tee b x;
      local_get b x;
      byte b 0x9d (* f64.trunc *);
      byte b 0x61;
      local_get b x;
      byte b 0x99;
      f64_const b 9007199254740991.;
      byte b 0x65 (* f64.le *);
      i32_and b;
      bool_of_i32 b
  | Erase.Float_add | Erase.Float_sub | Erase.Float_mul | Erase.Float_div ->
      floats ();
      byte b
        (match op with
        | Erase.Float_add -> 0xa0
        | Erase.Float_sub -> 0xa1
        | Erase.Float_mul -> 0xa2
        | _ -> 0xa3);
      box_float b
  | Erase.Float_negate | Erase.Float_sqrt ->
      one ();
      unbox_float b;
      byte b (if op = Erase.Float_negate then 0x9a else 0x9f);
      box_float b
  | Erase.Float_from_nat ->
      one ();
      call b (Naturals.nat_to_float m);
      box_float b
  | Erase.Word_to_nat ->
      one ();
      Builder.unbox_word b;
      call b (Limbs.nat_of_u64 m)
  | Erase.Word_from_nat ->
      one ();
      call b (Naturals.nat_to_word m);
      Builder.box_word b
  | Erase.Force -> (
      match args with
      | [ x; fn ] ->
          let value = local f Builder.Any in
          expr ctx f x;
          local_set b value;
          expr ctx f fn;
          local_get b value;
          call b ctx.apply
      | _ -> refuse "a force arity")

(* Statements leave a function by [return], so every arm ends there and a
   fall-through is unreachable. [depth] counts the blocks between the
   statement and the loop of a self tail call. Expressions and statements
   are one group, because a call of a string fold emits its loop. *)
and stmt (ctx : Operands.context) (f : Builder.fn) ~parameters ~depth
    (s : Erase.stmt) =
  let b = f.code in
  match s with
  | Erase.Return e ->
      expr ctx f e;
      Builder.return_ b
  | Erase.Let (index, e, rest) ->
      expr ctx f e;
      local_set b (ir_local f index);
      stmt ctx f ~parameters ~depth rest
  | Erase.Unreachable -> unreachable b
  | Erase.Again (Erase.Local first :: rest)
    when match f.fused with Some (tail, _, _) -> tail = first | None -> false
    -> (
      (* The rest of the list is the string after the current code point. *)
      match f.fused with
      | Some (_, index, width) ->
          let temporaries = List.map (fun _ -> local f Builder.Any) rest in
          List.iter2
            (fun a t ->
              expr ctx f a;
              local_set b t)
            rest temporaries;
          List.iter2
            (fun t p ->
              local_get b t;
              local_set b p)
            temporaries (List.tl parameters);
          local_get b index;
          local_get b width;
          Builder.i32_add b;
          local_set b index;
          Builder.br b depth
      | None -> unreachable b)
  | Erase.Again args ->
      let temporaries = List.map (fun _ -> local f Builder.Any) args in
      List.iter2
        (fun a t ->
          expr ctx f a;
          local_set b t)
        args temporaries;
      List.iter2
        (fun t p ->
          local_get b t;
          local_set b p)
        temporaries parameters;
      Builder.br b depth
  | Erase.Literal_switch { scrutinee; arms; default } ->
      let s = ir_local f scrutinee in
      List.iter
        (fun (value, body) ->
          (match (value : Erase.literal) with
          | Erase.Natural digits -> (
              match int_of_string_opt digits with
              | Some n when n < Limbs.small_limit ->
                  (* Only a small natural equals a small literal. *)
                  local_get b s;
                  test b i31_heap;
                  if_ b (Some Builder.I32);
                  encoded b s;
                  i32_const b (n + 2);
                  i32_eq b;
                  else_ b;
                  i32_const b 0;
                  end_ b
              | _ ->
                  local_get b s;
                  Naturals.nat_literal b digits;
                  call b (Naturals.nat_equal ctx.m))
          | Erase.Boolean value ->
              local_get b s;
              i32_of_bool b;
              i32_const b (if value then 1 else 0);
              i32_eq b
          | Erase.Character scalar ->
              local_get b s;
              unbox_char b;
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
          | Erase.Float _ -> refuse "a float literal pattern");
          if_ b None;
          stmt ctx f ~parameters ~depth:(depth + 1) body;
          end_ b)
        arms;
      stmt ctx f ~parameters ~depth default
  | Erase.Switch { scrutinee; kind; arms; default; _ } -> (
      let s = ir_local f scrutinee in
      let find tag =
        List.find_opt (fun (arm : Erase.arm) -> arm.tag = tag) arms
      in
      let fallback = Option.value default ~default:Erase.Unreachable in
      let body depth = function
        | Some (arm : Erase.arm) -> stmt ctx f ~parameters ~depth arm.body
        | None -> stmt ctx f ~parameters ~depth fallback
      in
      let bind_fields (arm : Erase.arm) =
        (* A record split binds every retained field in order; a constructor's
           fields are named f0, f1, …. *)
        List.iteri
          (fun position (index, field) ->
            local_get b s;
            data_field b
              (match kind with
              | Erase.Record_split -> position
              | _ ->
                  int_of_string (String.sub field 1 (String.length field - 1)));
            local_set b (ir_local f index))
          arm.binds
      in
      match kind with
      | Erase.Natural_switch ->
          (* Zero is only ever the small natural 0. *)
          local_get b s;
          test b i31_heap;
          if_ b (Some Builder.I32);
          encoded b s;
          i32_const b 2;
          i32_eq b;
          else_ b;
          i32_const b 0;
          end_ b;
          if_ b None;
          body (depth + 1) (find 0);
          else_ b;
          (match find 1 with
          | Some arm ->
              List.iter
                (fun (index, _) ->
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
                  end_ b;
                  local_set b (ir_local f index))
                arm.binds
          | None -> ());
          body (depth + 1) (find 1);
          end_ b;
          unreachable b
      | Erase.Boolean_switch ->
          local_get b s;
          i32_of_bool b;
          if_ b None;
          body (depth + 1) (find 1);
          else_ b;
          body (depth + 1) (find 0);
          end_ b;
          unreachable b
      | Erase.Record_split -> (
          match arms with
          | [ arm ] ->
              bind_fields arm;
              stmt ctx f ~parameters ~depth arm.body
          | _ -> stmt ctx f ~parameters ~depth fallback)
      | Erase.Tagged_switch when default = None && List.length arms = 1 ->
          (* The only possible constructor, as in a split on an erased
             proof such as [refl]: no test, and a field of an erased value
             is erased. *)
          let arm = List.hd arms in
          List.iter
            (fun (index, field) ->
              local_get b s;
              test b Builder.data_type;
              if_ b (Some Builder.Any);
              local_get b s;
              data_field b
                (int_of_string (String.sub field 1 (String.length field - 1)));
              else_ b;
              Builder.ref_null_any b;
              end_ b;
              local_set b (ir_local f index))
            arm.binds;
          stmt ctx f ~parameters ~depth arm.body
      | Erase.Tagged_switch ->
          List.iter
            (fun (arm : Erase.arm) ->
              local_get b s;
              Builder.data_tag b;
              i32_const b arm.tag;
              i32_eq b;
              if_ b None;
              bind_fields arm;
              stmt ctx f ~parameters ~depth:(depth + 1) arm.body;
              end_ b)
            arms;
          stmt ctx f ~parameters ~depth fallback)

(* Decision 1362's string-fold fusion: a fold over [primStringToList s]
   becomes a loop over the code points of [s], with no list built. The loop
   takes the string and the fold's other parameters. *)
and fold (ctx : Operands.context) ~nil ~cons id =
  match Hashtbl.find_opt ctx.folds (id, nil, cons) with
  | Some found -> found
  | None ->
      let found =
        match Hashtbl.find_opt ctx.definitions id with
        | None -> None
        | Some d -> (
            match Erase.string_fold ~nil ~cons d with
            | None -> None
            | Some shape ->
                let rest = List.tl d.parameters in
                let params = List.map (fun _ -> Builder.Any) d.parameters in
                let m = ctx.m in
                Some
                  (Builder.helper m (Printf.sprintf "fold %d %d %d" id nil cons)
                     params [ Builder.Any ] (fun f b ->
                       List.iteri
                         (fun n index -> Hashtbl.replace f.ir index (n + 1))
                         rest;
                       let index = local f Builder.I32
                       and width = local f Builder.I32 in
                       let code = local f Builder.I32
                       and length = local f Builder.I32 in
                       local_get b 0;
                       call b (Strings.string_length m);
                       local_set b length;
                       Builder.loop b;
                       local_get b index;
                       local_get b length;
                       Builder.i32_ge_u b;
                       if_ b None;
                       f.fused <- None;
                       stmt ctx f
                         ~parameters:(List.mapi (fun n _ -> n) params)
                         ~depth:1 shape.on_nil;
                       end_ b;
                       Strings.decode m b ~string:0 ~index ~length ~code ~width;
                       Option.iter
                         (fun head ->
                           local_get b code;
                           box_char b;
                           local_set b (ir_local f head))
                         shape.head;
                       f.fused <- Some (shape.tail, index, width);
                       stmt ctx f
                         ~parameters:(List.mapi (fun n _ -> n) params)
                         ~depth:0 shape.on_cons;
                       f.fused <- None;
                       end_ b;
                       unreachable b)))
      in
      Hashtbl.replace ctx.folds (id, nil, cons) found;
      found
