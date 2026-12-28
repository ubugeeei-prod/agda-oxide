module arena where
import Agda.Builtin.Nat as N
open import Agda.Builtin.List using (List; []; _∷_)
build : N.Nat → List N.Nat → List N.Nat
build N.zero acc = acc
build (N.suc k) acc = build k (k ∷ acc)
total : N.Nat → List N.Nat → N.Nat
total acc [] = acc
total acc (x ∷ xs) = total (N._+_ acc x) xs
main : N.Nat → N.Nat
main n = total 0 (build n [])
