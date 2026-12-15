{-# OPTIONS --safe #-}
module run_length_encoding where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.String using (String; primStringFromList)

-- A row of black and white pixels changes colour at every run boundary.
-- Store only the first colour. Each count gives the number of extra
-- pixels after the first, so even a count of zero represents one pixel.
data Code : Set where
  empty : Code
  runs : Bool → Nat → List Nat → Code

-- Work from right to left. A matching pixel extends the first run.
-- A change of colour starts a new run and saves the previous count.
push : Bool → Code → Code
push b empty = runs b 0 []
push false (runs false n ns) = runs false (suc n) ns
push true  (runs true  n ns) = runs true  (suc n) ns
push false (runs true  n ns) = runs false 0 (n ∷ ns)
push true  (runs false n ns) = runs true  0 (n ∷ ns)

encode : List Bool → Code
encode [] = empty
encode (b ∷ bs) = push b (encode bs)

-- Read true as black (#) and false as white (.). The row is ###..#.
row : List Bool
row = true ∷ true ∷ true ∷ false ∷ false ∷ true ∷ []

three-runs : encode row ≡ runs true 2 (1 ∷ 0 ∷ [])
three-runs = refl

flip : Bool → Bool
flip false = true
flip true = false

copies : Bool → Nat → List Bool → List Bool
copies b zero bs = bs
copies b (suc n) bs = b ∷ copies b n bs

expand : Bool → List Nat → List Bool
expand b [] = []
expand b (n ∷ ns) = b ∷ copies b n (expand (flip b) ns)

decode : Code → List Bool
decode empty = []
decode (runs b n ns) = expand b (n ∷ ns)

-- Decoding after one push restores exactly one pixel at the front.
decode-push : (b : Bool) (c : Code) → decode (push b c) ≡ (b ∷ decode c)
decode-push b empty = refl
decode-push false (runs false n ns) = refl
decode-push true  (runs true  n ns) = refl
decode-push false (runs true  n ns) = refl
decode-push true  (runs false n ns) = refl

decode-encode : (bs : List Bool) → decode (encode bs) ≡ bs
decode-encode [] = refl
decode-encode (b ∷ bs) rewrite decode-push b (encode bs) | decode-encode bs = refl

-- In the other direction, consume an extra pixel if there is one.
-- At zero the next run starts with the opposite colour, so push keeps
-- the boundary. No two codes can describe the same row.
encode-run : (b : Bool) (n : Nat) (ns : List Nat) →
  encode (expand b (n ∷ ns)) ≡ runs b n ns
encode-run b zero [] = refl
encode-run false zero (m ∷ ms) rewrite encode-run true m ms = refl
encode-run true zero (m ∷ ms) rewrite encode-run false m ms = refl
encode-run false (suc n) ns rewrite encode-run false n ns = refl
encode-run true (suc n) ns rewrite encode-run true n ns = refl

encode-decode : (c : Code) → encode (decode c) ≡ c
encode-decode empty = refl
encode-decode (runs b n ns) = encode-run b n ns

length : List Nat → Nat
length [] = 0
length (_ ∷ xs) = suc (length xs)

run-count : Code → Nat
run-count empty = 0
run-count (runs b n ns) = suc (length ns)

draw : List Bool → List Char
draw [] = []
draw (true ∷ bs) = '#' ∷ draw bs
draw (false ∷ bs) = '.' ∷ draw bs

-- Try changing the second pixel of row to false. How many runs appear?
encoded-runs : Nat
encoded-runs = run-count (encode row)

decoded-row : String
decoded-row = primStringFromList (draw (decode (encode row)))

count-example : encoded-runs ≡ 3
count-example = refl

picture-example : decoded-row ≡ "###..#"
picture-example = refl

alternating : encode (false ∷ true ∷ false ∷ []) ≡ runs false 0 (0 ∷ 0 ∷ [])
alternating = refl

empty-row : encode [] ≡ empty
empty-row = refl
