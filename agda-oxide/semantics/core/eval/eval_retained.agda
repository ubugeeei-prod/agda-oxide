{-# OPTIONS --safe --without-K #-}

module eval_retained where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- Expensive lossy calls kept across the reductions of one declaration
-- (decision 2331). [run e q] is the result of call [q] while the
-- retraction count is [e]. The model assumes that this result is fixed
-- for each count: an assignment only adds a solution or a definition,
-- and consumers force what they read. A retraction or a withheld
-- definition starts a new count. The table remembers the count its
-- entries were completed at and answers only at that count. An
-- evaluation that saw the count change saves nothing.
-- [agrees] holds for every table of saved entries, so the evaluator may
-- drop entries or move them between buckets as the table grows.
module RetainedCalls (Epoch Call Result : Set)
    (run : Epoch → Call → Result)
    (same-epoch : (e f : Epoch) → Maybe (e ≡ f))
    (match : (q key : Call) → Maybe (q ≡ key)) where

  sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  data Entry (e : Epoch) : Set where
    saved : (key : Call) (v : Result) → run e key ≡ v → Entry e

  record Table : Set where
    constructor table
    field
      epoch : Epoch
      entries : List (Entry epoch)

  search : ∀ {e} → Call → List (Entry e) → Maybe Result
  search q [] = nothing
  search q (saved key v _ ∷ rest) with match q key
  ... | just _ = just v
  ... | nothing = search q rest

  find : Epoch → Call → Table → Maybe Result
  find now q (table e entries) with same-epoch e now
  ... | just _ = search q entries
  ... | nothing = nothing

  -- The evaluator falls back to [run] on a miss.
  lookup : Epoch → Call → Table → Result
  lookup now q t with find now q t
  ... | just v = v
  ... | nothing = run now q

  search-agrees : ∀ {e} q (entries : List (Entry e)) v →
    search q entries ≡ just v → run e q ≡ v
  search-agrees q (saved key w done ∷ rest) v found with match q key
  search-agrees q (saved key w done ∷ rest) .w refl | just refl = done
  ... | nothing = search-agrees q rest v found

  find-agrees : ∀ now q t v → find now q t ≡ just v → run now q ≡ v
  find-agrees now q (table e entries) v found with same-epoch e now
  find-agrees now q (table e entries) v found | just refl =
    search-agrees q entries v found
  find-agrees now q (table e entries) v () | nothing

  agrees : ∀ now q t → lookup now q t ≡ run now q
  agrees now q t with find now q t in found
  ... | just v = sym (find-agrees now q t v found)
  ... | nothing = refl

  -- [start] is the count when the evaluation began and [now] when it
  -- completed with [v]. A different count leaves the table unchanged. A
  -- table from another count is replaced by an empty one first.
  save : (start now : Epoch) (q : Call) (v : Result) → run now q ≡ v →
    Table → Table
  save start now q v done t with same-epoch start now
  save start now q v done (table e entries) | just _ with same-epoch e now
  ... | just refl = table e (saved q v done ∷ entries)
  ... | nothing = table now (saved q v done ∷ [])
  save start now q v done t | nothing = t

-- Large values of finished constants, kept across declarations. [run id] is
-- the value of constant [id] under the current seals. The evaluator drops the
-- table when a seal changes and saves nothing during a trial, so the model
-- fixes [run]. [same] is physical equality: it may miss equal values. A
-- solution that holds [named c] in place of a value evaluates to that value.
module KeptConstants (Constant Value : Set) (run : Constant → Value)
    (same : (v w : Value) → Maybe (v ≡ w)) where

  data Kept : Set where
    kept : (c : Constant) (v : Value) → run c ≡ v → Kept

  data Solution : Set where
    named : Constant → Solution
    copied : Value → Solution

  evaluate : Solution → Value
  evaluate (named c) = run c
  evaluate (copied v) = v

  solve : List Kept → Value → Solution
  solve [] v = copied v
  solve (kept c w _ ∷ rest) v with same w v
  ... | just _ = named c
  ... | nothing = solve rest v

  solve-agrees : ∀ table v → evaluate (solve table v) ≡ v
  solve-agrees [] v = refl
  solve-agrees (kept c w done ∷ rest) v with same w v
  solve-agrees (kept c w done ∷ rest) .w | just refl = done
  ... | nothing = solve-agrees rest v

-- Sealing a definition replaces its value. A kept value stays when it was
-- saved while only definitions older than the sealed one were complete.
-- [Below c] is a value expression that refers only to definitions below [c],
-- as all complete definitions do. Two states of the definitions that agree
-- below [c] give it the same value, so sealing one from [c] on changes
-- nothing, and the name of the constant still stands for the kept value.
module Seals (Value : Set) (apply : Value → Value → Value) where
  open import Agda.Builtin.Nat using (Nat; suc)

  data _<_ : Nat → Nat → Set where
    here : ∀ {n} → n < suc n
    there : ∀ {m n} → m < n → m < suc n

  data Below (c : Nat) : Set where
    refers : (id : Nat) → id < c → Below c
    applies : Below c → Below c → Below c

  value : ∀ {c} → (Nat → Value) → Below c → Value
  value state (refers id _) = state id
  value state (applies f a) = apply (value state f) (value state a)

  Agree : Nat → (before after : Nat → Value) → Set
  Agree c before after = ∀ id → id < c → before id ≡ after id

  cong₂ : ∀ {f g a b} → f ≡ g → a ≡ b → apply f a ≡ apply g b
  cong₂ refl refl = refl

  kept-stays : ∀ {c} before after → Agree c before after →
    (e : Below c) → value before e ≡ value after e
  kept-stays before after agree (refers id older) = agree id older
  kept-stays before after agree (applies f a) =
    cong₂ (kept-stays before after agree f) (kept-stays before after agree a)

-- Calls made while a transport line is read back. The result holds no call
-- names, so it depends on an argument only through its [image]. A saved
-- result therefore answers every call whose argument has the same image.
module LineCalls (Callee Argument Image Result : Set)
    (image : Argument → Image) (read : Callee → Image → Result) where

  run : Callee → Argument → Result
  run f x = read f (image x)

  shared : ∀ f x y v → image x ≡ image y → run f y ≡ v → run f x ≡ v
  shared f x y v same done with image x
  shared f x y v refl done | _ = done

-- A projection that takes more arguments than its record. The evaluator
-- selects the function first and delays only the application. [force]
-- computes the delayed value, so it equals the immediate one.
module DelayedField (Record Function Argument Value : Set)
    (select : Record → Function) (apply : Function → Argument → Value) where

  data Delayed : Set where
    pending : Function → Argument → Delayed

  force : Delayed → Value
  force (pending f x) = apply f x

  delay : Record → Argument → Delayed
  delay r x = pending (select r) x

  delay-agrees : ∀ r x → force (delay r x) ≡ apply (select r) x
  delay-agrees r x = refl
