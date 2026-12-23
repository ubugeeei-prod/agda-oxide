let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  Test.describe "termination term visits" @@ fun it ->
  it "should distinguish an indexed predecessor from its reconstruction"
    (fun () ->
      let source arg =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero n = leaf n
grow (suc k) n = fork (grow k n) (grow k (suc n))
data Input (t : Tree) : Set where
  accept : Input t
data W : Nat → Set where
  z : W zero
  s : (k : Nat) → W k → W (suc k)
test : (n : Nat) → Input (grow 4 n) → (m : Nat) → W m → Nat
test n p m w = aux m w
  where
    aux : (i : Nat) → W i → Nat
    aux .zero z = n
    aux .(suc k) (s k v) = aux %s
|}
          arg
      in
      accepts ~bare:true (source "k v");
      rejects ~bare:true (source "(suc k) (s k v)")
        "termination checking failed for aux");
  it "should keep mutual calls beside an earlier component in a solved index"
    (fun () ->
      let source pragma argument =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Box : Nat → Set where
  box : (n : Nat) → Box n
peek : {n : Nat} → Box n → Nat
peek {n} _ = n

mutual
  id : Nat → Nat
  id n = n
  %s
  f : Nat → Nat
  f zero = zero
  f (suc n) = peek {id (g n)} (box _)
  g : Nat → Nat
  g n = peek {id (f (%s))} (box _)
|}
          pragma argument
      in
      List.iter
        (fun pragma ->
          accepts ~bare:true (source pragma "n");
          rejects ~bare:true (source pragma "suc n")
            "termination checking failed for f")
        [ ""; "{-# INLINE id #-}" ])
