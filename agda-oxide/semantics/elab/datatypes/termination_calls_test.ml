let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "termination call traversal" @@ fun it ->
  it "should ensure that a call that does not decrease is rejected" (fun () ->
      rejects "loop : ℕ → ℕ\nloop n = loop n\n"
        "termination checking failed for loop";
      rejects "grow : ℕ → ℕ\ngrow n = grow (suc n)\n"
        "termination checking failed for grow";
      rejects "bad : ℕ → ℕ\nbad zero = zero\nbad (suc n) = bad (suc n)\n"
        "termination checking failed for bad";
      rejects "x : ℕ\nx = x\n" "termination checking failed for x");
  it "should follow recursive arguments through applied module members"
    (fun () ->
      let source member argument =
        "module M (X : Set) where\n  " ^ member
        ^ " T : Set where\nBad : Set\nopen M " ^ argument ^ "\nBad = T\n"
      in
      List.iter
        (fun member ->
          accepts (source member "ℕ");
          rejects (source member "Bad") "termination checking failed for Bad")
        [ "data"; "record" ];
      rejects
        {|
module M (X : Set) where
  data T : Set where
Bad : Set
Bad = T
  where
    open M Bad
|}
        "termination checking failed for Bad");
  it "should count a smaller numeral below a literal pattern" (fun () ->
      (* As pinned Agda 2.8.0: a numeral is a proper subterm of a larger
         literal pattern, and the same numeral is no decrease. *)
      accepts "f : ℕ → ℕ\nf 5 = f 3\nf _ = 0\n";
      rejects "f : ℕ → ℕ\nf 3 = f 3\nf _ = 0\n"
        "termination checking failed for f");
  it "should ensure that lexicographic descent is found" (fun () ->
      accepts
        {|
ack : ℕ → ℕ → ℕ
ack zero n = suc n
ack (suc m) zero = ack m (suc zero)
ack (suc m) (suc n) = ack m (ack (suc m) n)
|};
      (* Arguments may swap as long as every cycle decreases. *)
      accepts {|
swap : ℕ → ℕ → ℕ
swap zero n = n
swap (suc m) n = swap n m
|});
  it "should keep eta expansion for aliases that expose a function" (fun () ->
      let source result call =
        Printf.sprintf
          {|open import Agda.Builtin.Nat using (Nat; zero; suc)
Result : Nat → Set
Result n = %s
mutual
  f : (x : Nat) → Result x
  f x = g x
  g : (x : Nat) → Result x
  %s
|}
          result call
      in
      let function_case y =
        source "Nat → Nat" ("g x zero = zero\n  g x (suc y) = f x " ^ y)
      in
      (* Check both the syntactic Cubical shortcut and the evaluated
         datatype head used after instantiation without path builtins. *)
      let check options =
        accepts ~options ~bare:true (function_case "y");
        let reject src =
          rejects ~options ~bare:true src "termination checking failed"
        in
        reject (function_case "(suc y)");
        accepts ~options ~bare:true
          (source "Nat" "g zero = zero\n  g (suc n) = f n");
        reject (source "Nat" "g x = f x")
      in
      check "{-# OPTIONS --safe --cubical #-}\n";
      check "{-# OPTIONS --safe --without-K --lossy-unification #-}\n";
      check "{-# OPTIONS --safe --without-K #-}\n");
  it "should preserve refined parameters when a lossy clause returns a function"
    (fun () ->
      let source argument =
        {|{-# OPTIONS --safe --without-K --lossy-unification #-}
open import Agda.Builtin.Nat using (Nat; zero; suc)
mutual
  f : Nat → Nat → Nat
  f zero = suc
  f (suc x) = g x
  g : Nat → Nat → Nat
  g x = f |}
        ^ argument ^ "\n"
      in
      accepts ~bare:true (source "x");
      rejects ~bare:true (source "(suc x)") "termination checking failed");
  it "should eta-expand a clause over the rest of its type" (fun () ->
      (* Agda's [etaExpandClause]: [f x = g x] is checked as
         [f x y = g x y], so the call from [g] decreases [f]'s second
         parameter. Pinned Agda 2.8.0 accepts the first and rejects the
         second. *)
      let source call =
        "mutual\n\
        \  f : ℕ → ℕ → ℕ\n\
        \  f x = g x\n\
        \  g : ℕ → ℕ → ℕ\n\
        \  g x zero = zero\n\
        \  g x (suc y) = " ^ call ^ "\n"
      in
      accepts (source "f x y");
      rejects (source "f x (suc y)") "termination checking failed")
