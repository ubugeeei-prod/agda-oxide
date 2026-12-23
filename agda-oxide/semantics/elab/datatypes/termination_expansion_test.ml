let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "termination expansion" @@ fun it ->
  it "should check recursive lets inside postponed constructor arguments"
    (fun () ->
      let source recursive last =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  leaf : Tree
  node : Tree → Tree → Tree
data Other : Set where
  alt : Other
  node : Tree → Tree → Other
choose : ∀ {A : Set} → A → A → A
choose x _ = x
f : Nat → Tree
f zero = leaf
f (suc n) =
  let a : Tree
      a = %s
      b : Tree
      b = node a a
      t = choose (node b b) %s
  in t
|}
          recursive last
      in
      accepts ~bare:true (source "f n" "leaf");
      rejects ~bare:true
        (source "f (suc n)" "leaf")
        "termination checking failed";
      rejects ~bare:true (source "f n" "alt") "Other !=< Tree");
  it "should find calls in later helpers and solved implicit arguments"
    (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let header =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Box : Nat → Set where
  box : (n : Nat) → Box n
peek : {n : Nat} → Box n → Nat
peek {n} _ = n
|}
      in
      (* A where helper is declared after the function it belongs to. *)
      rejects ~bare:true ~options
        (header
       ^ "f : Nat → Nat\n\
          f zero = zero\n\
          f (suc n) = h n\n\
         \  where\n\
         \    h : Nat → Nat\n\
         \    h m = f (suc m)\n")
        "termination checking failed for f";
      let implicit argument =
        header ^ "g : Nat → Nat\ng zero = zero\ng (suc n) = peek {" ^ argument
        ^ "} (box _)\n"
      in
      accepts ~bare:true ~options (implicit "g n");
      rejects ~bare:true ~options (implicit "g (suc n)")
        "termination checking failed for g")
