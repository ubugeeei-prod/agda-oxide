let register it =
  it "should compare the quantities and types of every local erasure dependency"
    (fun () ->
      let core = Term.create () in
      let set = Term.VSort (Term.VUniverse Term.zero_level) in
      let bind ctx erased ty =
        let x = Term.explicit "x" in
        Context.bind core ctx "x" { x with erased } ty
      in
      let pair erased ty = bind (bind (Context.empty ()) erased ty) false set in
      let outer = pair false set in
      let matches = Metas.same_erasure_scope outer in
      Test.assert_eq ~expected:true (matches (pair false set) 0);
      Test.assert_eq ~expected:false (matches (pair true set) 0);
      Test.assert_eq ~expected:true (matches (pair true set) 1);
      Test.assert_eq ~expected:false
        (matches (pair false (Term.VSort Term.VLevel_universe)) 0);
      Test.assert_eq ~expected:false (matches (bind outer false set) max_int));
  it "should share costly erasure openings only for the same closure and level"
    (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode ~max_steps:65536 () in
        let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
        let type_ = Term.Pi (Term.explicit "x", set, set) in
        let identity =
          Term.add_global core ~name:"id" ~type_
            ~type_value:(Eval.eval core [] type_)
            (Term.Function
               {
                 tree = Some (Term.Bind (Term.Body (Term.Var 0)));
                 constant = None;
                 builtin = None;
               })
        in
        let rec deep = function
          | 0 -> Term.Var 0
          | n -> Term.App (Term.Def identity, deep (n - 1))
        in
        let table = ref [||] in
        let open_at level closure =
          let before = Term.remaining_steps core in
          let value = Metas.open_erasure_body core table level closure in
          Test.assert_eq ~expected:(Term.VRigid (level, [])) value;
          before - Term.remaining_steps core
        in
        let closure () : Term.closure = { env = []; body = deep 300 } in
        let small : Term.closure = { env = []; body = deep 3 } in
        let small_table = ref [||] in
        ignore (Metas.open_erasure_body core small_table 1 small);
        Test.assert_eq ~expected:0 (Array.length !small_table);
        ignore (Metas.open_erasure_body ~sharing:true core small_table 1 small);
        Test.require
          (Array.length !small_table > 0)
          "did not share a short opening";
        let first = closure () in
        Test.assert_eq ~expected:true (open_at 1 first >= 256);
        Test.assert_eq ~expected:1 (open_at 1 first);
        Test.assert_eq ~expected:true (open_at 257 first >= 256);
        Test.assert_eq ~expected:true (open_at 1 (closure ()) >= 256);
        Test.assert_eq ~expected:1 (open_at 1 first)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should distinguish the captured variables of reopened erasure bodies"
    (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        let table = ref [||] in
        let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
        let type_ = Term.Pi (Term.explicit "x", set, set) in
        let identity =
          Term.add_global core ~name:"id" ~type_
            ~type_value:(Eval.eval core [] type_)
            (Term.Function
               {
                 tree = Some (Term.Bind (Term.Body (Term.Var 0)));
                 constant = None;
                 builtin = None;
               })
        in
        let body = Term.App (Term.Def identity, Term.Var 1) in
        let[@inline never] read level slot =
          let env = [ { Term.operand_raw = Term.VRigid (slot, []) } ] in
          let closure : Term.closure = { env; body } in
          let result =
            Metas.open_erasure_body ~sharing:true core table level closure
          in
          Test.assert_eq ~expected:(Term.VRigid (slot, [])) result;
          result
        in
        let first = read 2 0 in
        Test.require (first == read 2 0) "lost a shared opening";
        ignore (read 2 1);
        Test.require (first != read 3 0) "shared at another depth";
        Test.equal_int ~expected:0 (Term.depth core)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should recover field quantities before the record parameters are known"
    (fun () ->
      let source live =
        Printf.sprintf
          {|{-# OPTIONS --erasure #-}
module Test where
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Bool using (Bool; true)
record Box (@0 A : Set) : Set where
  no-eta-equality
  pattern
  constructor box
  field
    @0 value : A
    live : Bool

open Box using (value)
postulate step : (X : Set) {Y : Set} → X → Y

test : (@0 f : Bool → Bool) (g : Box Bool → Box Bool) →
       Box (∀ x → value (g (box (f x) true)) ≡ x) →
       (∀ x → g (box (f (value x)) %s) ≡ x)
test f g = inner g
  where
  inner : ∀ h →
       Box (∀ x → value (h (box (f x) true)) ≡ x) →
       (∀ x → h (box (f (value x)) %s) ≡ x)
  inner h = step (Box (∀ x → value (h (box (f x) true)) ≡ x))
|}
          live live
      in
      Source_cases.accepts ~bare:true (source "true");
      Source_cases.rejects ~bare:true (source "(f true)")
        "unsolved metavariable");
  it
    "should reduce a partial function before accepting its inferred runtime use"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let source declaration =
        Printf.sprintf
          {|open import Agda.Builtin.Equality using (_≡_; refl)
%s
use : {@0 A : Set} {f : A → A} → @0 f ≡ pass {A} → A → A
use {f = f} _ = f
test : {@0 A : Set} → A → A
test {A} = use (refl {x = pass {A}})
|}
          declaration
      in
      let signature = "pass : {A : Set} → A → A" in
      Source_cases.accepts ~bare:true ~options
        (source (signature ^ "\npass x = x"));
      Source_cases.rejects ~bare:true ~options
        (source ("postulate " ^ signature))
        "unsolved metavariable");
  it "should reject an erased capture left in an inferred function body"
    (fun () ->
      Source_cases.rejects ~bare:true ~options:"{-# OPTIONS --erasure #-}\n"
        {|open import Agda.Builtin.Equality using (_≡_; refl)
keep : {A : Set} → A → A → A
keep v x = v
use : {@0 A : Set} {@0 v : A} {f : A → A} → @0 f ≡ keep {A} v → A → A
use {f = f} _ = f
test : {@0 A : Set} {@0 v : A} → A → A
test {A} {v} = use {v = v} (refl {x = keep {A} v})
|}
        "unsolved metavariable");
  it "should check every distinct branch of a shared erasure solution"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let rec shared = function
        | 0 -> "Base"
        | n -> "twice (" ^ shared (n - 1) ^ ")"
      in
      let source body depth last =
        {|postulate
  @0 hidden : Set
  Base : Set
  Pair : Set → Set → Set
  P : Set → Set
  infer : {X : Set} → P X

twice : Set → Set
twice X = |}
        ^ body ^ {|

test : P (Pair (|} ^ shared depth ^ ") " ^ last
        ^ ")\ntest = infer\n"
      in
      let check source =
        Source_cases.accepts ~bare:true ~options (source "Base");
        Source_cases.rejects ~bare:true ~options (source "hidden")
          "Cannot solve erasure constraint"
      in
      check (source "Pair X X" 11);
      check (source "Pair (Base → X) (Base → X)" 13));
  it "should distinguish alternating pairs after a long erasure walk" (fun () ->
      let options = "{-# OPTIONS --erasure --without-K #-}\n" in
      let rec grow = function
        | 0 -> "Pair"
        | n -> "grow (" ^ grow (n - 1) ^ ")"
      in
      let source depth last =
        {|
postulate
  @0 hidden : Set
  Base Other : Set
  Pair : Set → Set → Set
  P : Set → Set
  infer : {X : Set} → P X

grow : (Set → Set → Set) → Set → Set → Set
grow f X Y = f (Pair X Y) (Pair Y X)

test : P (Pair (|}
        ^ grow depth ^ " Base Other) " ^ last ^ ")\ntest = infer\n"
      in
      List.iter
        (fun depth ->
          Source_cases.accepts ~bare:true ~options (source depth "Base");
          Source_cases.rejects ~bare:true ~options (source depth "hidden")
            "Cannot solve erasure constraint")
        [ 14; 20 ])
