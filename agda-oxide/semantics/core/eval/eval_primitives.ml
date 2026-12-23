module Interval = Eval_interval
module Literals = Eval_literals
module Operands = Eval_operands

(* Reduce a natural to a Unicode scalar as Agda does. A surrogate becomes
   the replacement character. *)
let scalar_of_natural number =
  let scalar =
    match number with
    | Term.Nat n -> n mod 0x110000
    | _ -> (
        (* [natural_div_mod] divides by the successor of its argument. *)
        match Term.natural_div_mod number (Term.Nat 0x10ffff) with
        | _, Term.Nat n -> n
        | _ -> raise (Term.Internal "character remainder"))
  in
  if scalar >= 0xd800 && scalar <= 0xdfff then 0xfffd else scalar

(* Split a string into its first character and the rest. The rest shares
   its bytes until less than half of them are still in use. *)
let uncons_text st ~just ~pair bytes start =
  let head = Utf8.decode bytes ~offset:start in
  if head.#scalar < 0 then
    raise (Term.Internal "invalid UTF-8 in a checked string");
  let start = start + head.#width in
  let suffix = String.length bytes - start in
  let tail =
    if start >= suffix then (
      Term.charge st suffix;
      Term.text (String.sub bytes start suffix))
    else Term.Text (bytes, start)
  in
  let tail = Term.VLit tail in
  Term.VCon
    ( just,
      [
        {
          Term.operand_raw =
            Term.VCon
              ( pair,
                [
                  { Term.operand_raw = tail };
                  { Term.operand_raw = Term.VLit (Term.Character head.#scalar) };
                ] );
        };
      ] )

let append_text st left left_start right right_start =
  let size = String.length left - left_start in
  let added = String.length right - right_start in
  if added > Sys.max_string_length - size then
    raise (Term.Resource_exhausted Term.Literal);
  Term.charge st (size + added);
  let joined =
    if left_start = 0 && right_start = 0 then left ^ right
    else
      let output = Bytes.create (size + added) in
      Bytes.blit_string left left_start output 0 size;
      Bytes.blit_string right right_start output size added;
      Bytes.unsafe_to_string output
  in
  Term.VLit (Term.text joined)

let rec apply_strict (engine : Operands.engine) st id strict arguments =
  match arguments with
  | _ :: _ :: _ :: _ :: input :: continuation :: rest ->
      Term.tick st;
      Term.enter st;
      let input = engine.force st input in
      let blocker =
        match input with
        | Term.VCall _ | Term.VPending _ | Term.VField_transport _ ->
            assert false
        | Term.VFlex (meta, _) -> Some meta
        | Term.VBlocked (_, _, blocker) -> Some blocker
        | Term.VDef (head, _) -> (
            match (Term.global st head).Term.definition with
            | Term.Datatype _ -> None
            | _ when head = Term.erased -> None
            | _ -> Some Term.rigid)
        | Term.VRigid _ -> Some Term.rigid
        | Term.VCon _ | Term.VLam _ | Term.VPi _ | Term.VSort _ | Term.VLit _
        | Term.VLevel _ ->
            None
      in
      let result =
        match blocker with
        | Some blocker -> Term.VBlocked (id, Term.spine_of arguments, blocker)
        | None ->
            let result =
              match strict with
              | Term.Force -> engine.apply st continuation input
              | Term.Force_lemma refl -> Term.VCon (refl, [])
            in
            engine.apply_all st result rest
      in
      st.Term.depth <- st.depth - 1;
      result
  | _ -> Term.VDef (id, Term.spine_of arguments)

and apply_text (engine : Operands.engine) st id operation arguments =
  let blocked first second =
    let blocker = function
      | Term.VFlex (meta, _) | Term.VBlocked (_, _, meta) -> meta
      | _ -> Term.rigid
    in
    let first = blocker first in
    Term.VBlocked
      ( id,
        Term.spine_of arguments,
        if first = Term.rigid then blocker second else first )
  in
  let boolean value =
    Term.VCon ((if value then st.Term.bool_true else st.bool_false), [])
  in
  Term.tick st;
  match (operation, arguments) with
  | ( ( Term.Char_to_nat | Term.Nat_to_char | Term.Char_property _
      | Term.Char_upper | Term.Char_lower | Term.Show_char | Term.Show_string
      | Term.String_to_list _ | Term.String_from_list _ | Term.String_uncons _
      | Term.Show_nat | Term.Show_int _ ),
      [ input ] ) -> (
      let input = engine.force st input in
      match (operation, input) with
      | Term.Char_to_nat, Term.VLit (Term.Character scalar) ->
          Term.VLit (Term.Nat scalar)
      | Term.Nat_to_char, Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number)
        ->
          Term.VLit (Term.Character (scalar_of_natural number))
      | Term.Show_nat, Term.VLit (Term.Nat number) ->
          Term.VLit (Term.text (string_of_int number))
      | Term.Show_nat, Term.VLit (Term.Wide_nat number) ->
          Term.VLit (Term.text (Term.Wide.to_string number))
      | Term.Char_property property, Term.VLit (Term.Character scalar) ->
          boolean (Literals.character_property property scalar)
      | Term.Char_upper, Term.VLit (Term.Character scalar) ->
          Term.VLit (Term.Character (Unicode.to_upper scalar))
      | Term.Char_lower, Term.VLit (Term.Character scalar) ->
          Term.VLit (Term.Character (Unicode.to_lower scalar))
      | Term.Show_char, Term.VLit (Term.Character scalar) ->
          Term.VLit (Term.text (Literals.display_character scalar))
      | Term.Show_string, Term.VLit (Term.Text (bytes, start)) ->
          Term.VLit (Term.text (Literals.display_string st bytes ~start))
      | Term.String_to_list constructors, Term.VLit (Term.Text (bytes, start))
        ->
          Literals.string_to_list st constructors bytes ~start
      | Term.String_from_list constructors, value -> (
          match string_from_list engine st constructors value with
          | Ok bytes -> Term.VLit (Term.text bytes)
          | Error stuck -> blocked stuck stuck)
      | Term.String_uncons { Term.nothing; _ }, Term.VLit (Term.Text ("", _)) ->
          Term.VCon (nothing, [])
      | ( Term.String_uncons { Term.just; Term.pair; _ },
          Term.VLit (Term.Text (bytes, start)) ) ->
          uncons_text st ~just ~pair bytes start
      | ( Term.Show_int { positive; negative },
          Term.VCon (constructor, [ magnitude ]) )
        when constructor = positive || constructor = negative -> (
          let magnitude = Operands.force_operand st magnitude in
          match engine.force st magnitude with
          | Term.VLit (Term.Nat number) ->
              let value =
                if constructor = positive then number else -1 - number
              in
              Term.VLit (Term.text (string_of_int value))
          | Term.VLit (Term.Wide_nat number) ->
              let value =
                if constructor = positive then Term.Wide.to_string number
                else
                  "-"
                  ^ Term.Wide.to_string
                      (Term.widen
                         (Term.natural_result (Term.Wide.add number Term.one)))
              in
              Term.VLit (Term.text value)
          | magnitude -> blocked magnitude magnitude)
      | _ -> blocked input input)
  | (Term.Char_equal | Term.String_append | Term.String_equal), [ left; right ]
    -> (
      let left = engine.force st left and right = engine.force st right in
      match (operation, left, right) with
      | ( Term.Char_equal,
          Term.VLit (Term.Character left),
          Term.VLit (Term.Character right) ) ->
          boolean (left = right)
      | ( Term.String_append,
          Term.VLit (Term.Text ("", _)),
          (Term.VLit (Term.Text _) as right) ) ->
          right
      | ( Term.String_append,
          (Term.VLit (Term.Text _) as left),
          Term.VLit (Term.Text ("", _)) ) ->
          left
      | ( Term.String_append,
          Term.VLit (Term.Text (left, left_start)),
          Term.VLit (Term.Text (right, right_start)) ) ->
          append_text st left left_start right right_start
      | ( Term.String_equal,
          Term.VLit (Term.Text (left, left_start)),
          Term.VLit (Term.Text (right, right_start)) ) ->
          let size = String.length left - left_start in
          if left == right && left_start = right_start then boolean true
          else if size <> String.length right - right_start then boolean false
          else (
            Term.charge st size;
            boolean (Term.equal_text left left_start right right_start))
      (* Agda observes the first argument before the second. A rigid
         neutral on the left keeps the application stuck even after a
         hole on the right is solved. Only a literal can advance it. *)
      | _, Term.VLit _, _ -> blocked left right
      | _ -> blocked left left)
  | _ -> Term.VDef (id, Term.spine_of arguments)

(* Agda qualifies the constructor of a datatype by the datatype, whose module
   holds it. A record's constructor belongs to the enclosing module. *)
and qualified_name st id =
  let name = (Term.global st id).Term.name in
  match (Term.global st id).Term.definition with
  | Term.Constructor { Term.datatype; _ }
    when match (Term.global st datatype).Term.definition with
         | Term.Datatype { Term.record; _ } -> not record
         | _ -> false ->
      let parts = String.split_on_char '.' name in
      (Term.global st datatype).Term.name ^ "."
      ^ List.nth parts (List.length parts - 1)
  | _ -> name

(* Name comparison uses definition and copy identities. Showing a name
   uses the spelling of the declaration or its copy. *)
and apply_name (engine : Operands.engine) st id operation arguments =
  let blocked value =
    let blocker =
      match value with
      | Term.VFlex (meta, _) | Term.VBlocked (_, _, meta) -> meta
      | _ -> Term.rigid
    in
    Term.VBlocked (id, Term.spine_of arguments, blocker)
  in
  match (operation, arguments) with
  | Term.Show_name, [ name ] -> (
      Term.tick st;
      match engine.force st name with
      | Term.VLit
          (Term.Name (Term.Defined_name name | Term.Refixed_name (name, _))) ->
          Term.VLit (Term.text (qualified_name st name))
      | Term.VLit (Term.Name (Term.Copied_name { spelling; _ })) ->
          Term.VLit (Term.text spelling)
      | name -> blocked name)
  | Term.Name_fixity kit, [ name ] -> (
      Term.tick st;
      match engine.force st name with
      | Term.VLit (Term.Name name) ->
          let fixity =
            match name with
            | Term.Refixed_name (_, fixity)
            | Term.Copied_name { refixed = Some fixity; _ } ->
                Some fixity
            | Term.Defined_name id | Term.Copied_name { target = id; _ } ->
                st.Term.globals.(id).Term.declared_fixity
          in
          let associativity, precedence =
            match fixity with
            | None -> (kit.non_assoc, Term.VCon (kit.unrelated, []))
            | Some (assoc, level) ->
                let constructor =
                  match assoc with
                  | Term.Left_assoc -> kit.left_assoc
                  | Term.Right_assoc -> kit.right_assoc
                  | Term.Non_assoc -> kit.non_assoc
                in
                ( constructor,
                  Term.VCon
                    ( kit.related,
                      [ { Term.operand_raw = Term.VLit (Term.Float level) } ] )
                )
          in
          Term.VCon
            ( kit.make,
              [
                { Term.operand_raw = precedence };
                { Term.operand_raw = Term.VCon (associativity, []) };
              ] )
      | value -> blocked value)
  | (Term.Name_equal | Term.Name_less), [ left; right ] -> (
      Term.tick st;
      match (engine.force st left, engine.force st right) with
      | Term.VLit (Term.Name left), Term.VLit (Term.Name right) ->
          let order = Term.compare_names left right in
          let value =
            if operation = Term.Name_equal then order = 0 else order < 0
          in
          Term.VCon ((if value then st.bool_true else st.bool_false), [])
      | Term.VLit (Term.Name _), other | other, _ -> blocked other)
  | _ -> Term.VDef (id, Term.spine_of arguments)

and apply_float (engine : Operands.engine) st id operation arguments =
  let result x = Term.VLit (Term.Float x) in
  let boolean b =
    Term.VCon ((if b then st.Term.bool_true else st.bool_false), [])
  in
  let nothing ids = Term.VCon (ids.Term.none, []) in
  let just ids value =
    Term.VCon (ids.Term.some, [ { Term.operand_raw = value } ])
  in
  let blocked value = Interval.blocked_primitive id arguments value in
  let integer ids value consume =
    match engine.force st value with
    | Term.VCon (con, [ payload ]) when con = ids.Term.pos || con = ids.negsuc
      -> (
        let payload = Operands.force_operand st payload in
        match engine.force st payload with
        | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as n) ->
            consume (con = ids.negsuc) n
        | value -> blocked value)
    | value -> blocked value
  in
  Term.tick st;
  match (operation, arguments) with
  | Term.Float_from_nat, [ input ] -> (
      match engine.force st input with
      | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as n) ->
          result (Literals.natural_float n)
      | other -> blocked other)
  | Term.Float_from_int ids, [ input ] ->
      integer ids input (fun negative n ->
          result (Literals.integer_float negative n))
  | Term.Float_encode (ids, optional), [ mantissa; exponent ] ->
      integer ids mantissa (fun neg_m m ->
          integer ids exponent (fun neg_e e ->
              match (m, e) with
              | Term.Nat m, Term.Nat e ->
                  let m = if neg_m then -1 - m else m in
                  let e = if neg_e then -1 - e else e in
                  if
                    m < -9007199254740991 || m > 9007199254740991 || e < -1075
                    || e > 971
                  then nothing optional
                  else just optional (result (ldexp (float_of_int m) e))
              | _ -> nothing optional))
  | Term.Float_binary operation, [ a; b ] -> (
      match engine.force st a with
      | Term.VLit (Term.Float x) -> (
          match engine.force st b with
          | Term.VLit (Term.Float y) -> (
              match operation with
              | Term.Pow -> result (Float.pow x y)
              | Term.Atan2 -> result (Literals.haskell_atan2 x y))
          | other -> blocked other)
      | other -> blocked other)
  | Term.Float_function operation, [ input ] -> (
      match engine.force st input with
      | Term.VLit (Term.Float x) ->
          result
            (match operation with
            | Term.Exp -> Float.exp x
            | Term.Log -> Float.log x
            | Term.Sin -> Float.sin x
            | Term.Cos -> Float.cos x
            | Term.Tan -> Float.tan x
            | Term.Asin -> Float.asin x
            | Term.Acos -> Float.acos x
            | Term.Atan -> Float.atan x
            | Term.Sinh -> Float.sinh x
            | Term.Cosh -> Float.cosh x
            | Term.Tanh -> Float.tanh x
            | Term.Asinh -> Stdlib.Float.asinh x
            | Term.Acosh -> Stdlib.Float.acosh x
            | Term.Atanh -> Stdlib.Float.atanh x)
      | other -> blocked other)
  | ( ( Term.Float_equal | Term.Float_less | Term.Float_le | Term.Float_add
      | Term.Float_sub | Term.Float_mul | Term.Float_div ),
      [ a; b ] ) -> (
      match engine.force st a with
      | Term.VLit (Term.Float x) -> (
          match engine.force st b with
          | Term.VLit (Term.Float y) -> (
              match operation with
              | Term.Float_equal -> boolean (x = y)
              | Term.Float_less -> boolean (x < y)
              | Term.Float_le -> boolean (x <= y)
              | Term.Float_add -> result (x +. y)
              | Term.Float_sub -> result (x -. y)
              | Term.Float_mul -> result (x *. y)
              | Term.Float_div -> result (x /. y)
              | _ -> raise (Term.Internal "binary float primitive"))
          | other -> blocked other)
      | other -> blocked other)
  | ( ( Term.Float_infinite | Term.Float_nan | Term.Float_negative_zero
      | Term.Float_safe_integer | Term.Float_negate | Term.Float_sqrt
      | Term.Float_to_word _ | Term.Float_round _ | Term.Float_decode _
      | Term.Float_to_ratio _ ),
      [ input ] ) -> (
      match engine.force st input with
      | Term.VLit (Term.Float x) -> (
          match operation with
          | Term.Float_infinite -> boolean (Float.is_infinite x)
          | Term.Float_nan -> boolean (Float.is_nan x)
          | Term.Float_negative_zero -> boolean (x = 0. && Float.sign_bit x)
          | Term.Float_safe_integer ->
              boolean (abs_float x < 0x1p53 && Float.is_integer x)
          | Term.Float_negate -> result (-.x)
          | Term.Float_sqrt -> result (sqrt x)
          | Term.Float_to_word optional ->
              if Float.is_nan x then nothing optional
              else
                let bits = Int64.bits_of_float x in
                let high = Int64.to_int (Int64.shift_right_logical bits 32) in
                let low = Int64.to_int bits land 0xffff_ffff in
                just optional (Term.VLit (Term.Word { high; low }))
          | Term.Float_round (mode, ids, optional) ->
              if Float.is_finite x then
                just optional
                  (Literals.integral_float ids (Literals.rounded_float mode x))
              else nothing optional
          | Term.Float_to_ratio (ids, pair) -> Literals.float_ratio ids pair x
          | Term.Float_decode (ids, optional, pair) ->
              if not (Float.is_finite x) then nothing optional
                (* The pinned normalizer divides out factors of two until
                  odd. Neither signed zero reaches that stopping point. *)
              else if x = 0. then raise (Term.Resource_exhausted Term.Steps)
              else
                let n, e = Literals.decode_float x in
                just optional
                  (Term.VCon
                     ( pair,
                       [
                         { Term.operand_raw = Literals.integer_value ids e };
                         { Term.operand_raw = Literals.integer_value ids n };
                       ] ))
          | _ -> raise (Term.Internal "unary float primitive"))
      | other -> blocked other)
  | _ -> Term.VDef (id, Term.spine_of arguments)

and apply_word (engine : Operands.engine) st id operation arguments =
  match arguments with
  | [ input ] -> (
      Term.tick st;
      match (operation, engine.force st input) with
      | Term.Word_from_nat, Term.VLit (Term.Nat number) ->
          if number < 0 then raise (Term.Resource_exhausted Term.Literal);
          Term.VLit
            (Term.Word { high = number lsr 32; low = number land 0xffff_ffff })
      | Term.Word_from_nat, Term.VLit (Term.Wide_nat number) ->
          let high, low = Term.Wide.low_word number in
          Term.VLit (Term.Word { high; low })
      | Term.Word_to_nat, Term.VLit (Term.Word { high; low }) ->
          if high > max_int lsr 32 then
            Term.VLit (Term.natural_of_wide (Term.Wide.of_word ~high ~low))
          else Term.VLit (Term.Nat ((high lsl 32) lor low))
      | _, input -> Interval.blocked_primitive id arguments input)
  | _ -> Term.VDef (id, Term.spine_of arguments)

and string_from_list (engine : Operands.engine) st { Term.nil; Term.cons } value
    =
  (* A known neutral tail prevents conversion even if every unknown
     character is solved. Expose that rigidity to comparison, retaining
     the first character blocker when this list could still reduce.
     Only inspect the available spine, without forcing more elements. *)
  let rec blocker head = function
    | Term.VRigid _ as tail -> tail
    | Term.VBlocked (_, _, reason) as tail when reason = Term.rigid -> tail
    | Term.VCon (constructor, [ tail; _ ]) when constructor = cons ->
        let tail = Operands.force_operand st tail in
        Term.tick st;
        blocker head tail
    | _ -> head
  in
  let rec write output value =
    Term.tick st;
    match engine.force st value with
    | Term.VCon (constructor, []) when constructor = nil ->
        Ok (Buffer.contents output)
    | Term.VCon (constructor, [ tail; head ]) when constructor = cons -> (
        let tail = Operands.force_operand st tail in
        let head = Operands.force_operand st head in
        match engine.force st head with
        | Term.VLit (Term.Character scalar) ->
            Term.charge st 4;
            if Buffer.length output > Sys.max_string_length - 4 then
              raise (Term.Resource_exhausted Term.Literal);
            Buffer.add_utf_8_uchar output (Uchar.of_int scalar);
            write output tail
        | (Term.VFlex (meta, _) | Term.VBlocked (_, _, meta)) as head
          when meta >= 0 ->
            Error (blocker head tail)
        | stuck -> Error stuck)
    | stuck -> Error stuck
  in
  match value with
  | Term.VCon (constructor, []) when constructor = nil -> Ok ""
  | Term.VCon (constructor, [ _; _ ]) when constructor = cons ->
      write (Buffer.create 64) value
  | stuck -> Error stuck
