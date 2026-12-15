module Support = Erase_support_test

let describe = Test.describe
let assert_eq, require, fail = Test.(assert_eq, require, fail)

let run () =
  describe "erased term lowering" @@ fun it ->
  let lower, definition, header = Support.(lower, definition, header) in
  it "should keep a natural split with its datatype and bind the predecessor"
    (fun () ->
      let program =
        lower (header ^ "pred : Nat → Nat\npred zero = zero\npred (suc n) = n\n")
      in
      match (definition program "pred").body with
      | Erase.Switch
          {
            kind = Erase.Natural_switch;
            arms =
              [
                { tag = 0; binds = []; _ };
                { tag = 1; binds = [ (_, "pred") ]; _ };
              ];
            default = None;
            _;
          } ->
          ()
      | _ -> fail "expected a two-armed natural switch");
  it "should mark absent constructors and absurd leaves unreachable" (fun () ->
      let program =
        lower
          (header
         ^ "data Three : Set where\n\
           \  one two three : Three\n\
            data Is-one : Three → Set where\n\
           \  yes : Nat → Is-one one\n\
            pick : Is-one one → Nat\n\
            pick (yes n) = n\n\
            never : Is-one two → Nat\n\
            never ()\n")
      in
      let rec switches = function
        | Erase.Switch { kind = Erase.Tagged_switch; arms; default; _ } ->
            (List.map (fun (arm : Erase.arm) -> arm.tag) arms, default)
            :: List.concat_map (fun (arm : Erase.arm) -> switches arm.body) arms
        | Erase.Let (_, _, rest) -> switches rest
        | _ -> []
      in
      (* A family with one constructor tests nothing; an absurd clause has
         no arm at all. *)
      assert_eq
        ~expected:[ ([ 0 ], None) ]
        (switches (definition program "pick").body);
      assert_eq
        ~expected:[ ([], Some Erase.Unreachable) ]
        (switches (definition program "never").body));
  it
    "should lower builtin addition to a primitive and a self tail call to a \
     loop" (fun () ->
      let program =
        lower
          (header
         ^ "sum : Nat → Nat → Nat\n\
            sum zero acc = acc\n\
            sum (suc n) acc = sum n (acc + suc n)\n")
      in
      let d = definition program "sum" in
      require d.loops "the definition loops";
      match d.body with
      | Erase.Switch
          {
            arms =
              [
                _;
                {
                  body = Erase.Again [ _; Erase.Primitive (Erase.Nat_add, _) ];
                  _;
                };
              ];
            _;
          } ->
          ()
      | _ -> fail "expected Again with an addition");
  it "should select one branch of if_then_else_ without computing the other"
    (fun () ->
      let program =
        lower
          (header
         ^ "open import Agda.Builtin.Bool using (Bool; true; false)\n\
            if_then_else_ : {A : Set} → Bool → A → A → A\n\
            if true then x else _ = x\n\
            if false then _ else y = y\n\
            pick : Bool → Nat → Nat\n\
            pick b n = if b then n + 1 else n\n")
      in
      match (definition program "pick").body with
      | Erase.Return
          (Erase.If
            ( Erase.Local _,
              Erase.Primitive (Erase.Nat_add, _),
              Erase.Local _,
              written )) ->
          (* The type argument is the first of if_then_else_'s four. *)
          let expected : Erase.written =
            { condition = 1; if_true = 2; if_false = 3 }
          in
          assert_eq ~expected written
      | _ -> fail "expected a lazy conditional")
