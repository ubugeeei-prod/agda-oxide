{-# OPTIONS --safe --without-K #-}

module static_map where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (Nat)

Key : Set
Key = List Nat

data ⊥ : Set where

data Compare (requested stored : Key) : Set where
  same : requested ≡ stored → Compare requested stored
  different : (requested ≡ stored → ⊥) → Compare requested stored

-- A slot can return its payload only after an exact comparison of its key.
verify : ∀ {A : Set} {requested stored} →
  Compare requested stored → A → Maybe A
verify (same equality) value = just value
verify (different inequality) value = nothing

hit-implies-equal : ∀ {A : Set} {requested stored} {value result : A}
  (compared : Compare requested stored) →
  verify compared value ≡ just result → requested ≡ stored
hit-implies-equal (same equality) result = equality
hit-implies-equal (different inequality) ()

hit-preserves-value : ∀ {A : Set} {requested stored} {value result : A}
  (compared : Compare requested stored) →
  verify compared value ≡ just result → value ≡ result
hit-preserves-value (same equality) refl = refl
hit-preserves-value (different inequality) ()

placed-member-is-found : ∀ {A : Set} {key} (compared : Compare key key) (value : A) →
  verify compared value ≡ just value
placed-member-is-found (same equality) value = refl
placed-member-is-found (different inequality) value with inequality refl
... | ()

-- The model above describes slot verification. The placement steps are
-- modelled below; native tests check the bounded search for displacements
-- and seeds and that every member of built tables is found.

------------------------------------------------------------------------
-- Placement keeps every member findable

-- `layout` assigns each bucket a code: -1 (vacant), -2 - slot for a
-- singleton, or a displacement d whose slots are `slot_index fingerprint d`.
-- A group of keys in one bucket is placed with displacement d only when
-- `fits` finds every proposed slot empty and distinct; `commit` then writes
-- the group. A singleton takes the next empty slot. The model takes bucket
-- and slot functions as given, represents the tables as functions, and
-- proves that each step keeps every key placed so far findable by the
-- lookup of `find_slice`. It does not model the hash functions, the sorting
-- of buckets by size or the probe and retry budgets. It reads the
-- serial-numbered marks as a fresh set for each displacement tried; the
-- last section proves that reading sound.

open import Agda.Builtin.Nat using (zero; suc; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)

data Code : Set where
  vacant : Code
  single : Nat → Code
  displaced : Nat → Code

-- Slot addresses: a displacement and a key give a slot.
Slots : Set
Slots = Nat → Key → Nat

address : Slots → Code → Key → Maybe Nat
address slot vacant key = nothing
address slot (single index) key = just index
address slot (displaced displacement) key = just (slot displacement key)

_∨_ : Bool → Bool → Bool
true ∨ right = true
false ∨ right = right

_∧_ : Bool → Bool → Bool
true ∧ right = right
false ∧ right = false

equal-key : Key → Key → Bool
equal-key [] [] = true
equal-key [] (b ∷ bs) = false
equal-key (a ∷ as) [] = false
equal-key (a ∷ as) (b ∷ bs) = (a == b) ∧ equal-key as bs

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl equal = equal

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero zero equal = refl
==-sound (suc m) (suc n) equal = cong suc (==-sound m n equal)

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

equal-key-refl : ∀ key → equal-key key key ≡ true
equal-key-refl [] = refl
equal-key-refl (a ∷ as) rewrite ==-refl a = equal-key-refl as

equal-key-sound : ∀ m n → equal-key m n ≡ true → m ≡ n
equal-key-sound [] [] equal = refl
equal-key-sound (a ∷ as) (b ∷ bs) equal with a == b in heads
... | true rewrite ==-sound a b heads = cong (b ∷_) (equal-key-sound as bs equal)

-- The table: a code for each bucket and an optional key for each slot.
record Table : Set where
  constructor table
  field
    codes : Nat → Code
    entries : Nat → Maybe Key

open Table using (codes; entries)

-- `find_slice` after the range checks: address, then compare exactly.
find : Slots → (Key → Nat) → Table → Key → Bool
find slot bucket stored key with address slot (codes stored (bucket key)) key
... | nothing = false
... | just index with entries stored index
...   | nothing = false
...   | just entry = equal-key key entry

-- A key is placed when its bucket code addresses a slot holding it.
data Placed (slot : Slots) (bucket : Key → Nat) (stored : Table) (key : Key) :
  Set where
  placed : ∀ index → address slot (codes stored (bucket key)) key ≡ just index →
    entries stored index ≡ just key → Placed slot bucket stored key

placed-found : ∀ slot bucket stored key → Placed slot bucket stored key →
  find slot bucket stored key ≡ true
placed-found slot bucket stored key (placed index addressed held)
  rewrite addressed | held = equal-key-refl key

-- A key reported present is the stored key; nonmembers are never found.
found-stored : ∀ slot bucket stored key → find slot bucket stored key ≡ true →
  Σ Nat (λ index → entries stored index ≡ just key)
found-stored slot bucket stored key found
  with address slot (codes stored (bucket key)) key
... | just index with entries stored index in held
...   | just entry rewrite equal-key-sound key entry found = index , held

data _∈_ (key : Key) : List Key → Set where
  here : ∀ {rest} → key ∈ (key ∷ rest)
  there : ∀ {other rest} → key ∈ rest → key ∈ (other ∷ rest)

-- Every key of a list is placed.
AllPlaced : Slots → (Key → Nat) → Table → List Key → Set
AllPlaced slot bucket stored keys =
  ∀ key → key ∈ keys → Placed slot bucket stored key

-- Point updates.
update-code : Nat → Code → (Nat → Code) → Nat → Code
update-code target code codes index with index == target
... | true = code
... | false = codes index

write : Nat → Key → (Nat → Maybe Key) → Nat → Maybe Key
write target key entries index with index == target
... | true = just key
... | false = entries index

update-other : ∀ target code codes index → (index == target) ≡ false →
  update-code target code codes index ≡ codes index
update-other target code codes index apart rewrite apart = refl

update-same : ∀ target code codes → update-code target code codes target ≡ code
update-same target code codes rewrite ==-refl target = refl

write-other : ∀ target key entries index → (index == target) ≡ false →
  write target key entries index ≡ entries index
write-other target key entries index apart rewrite apart = refl

write-same : ∀ target key entries → write target key entries target ≡ just key
write-same target key entries rewrite ==-refl target = refl

occupied : Maybe Key → Bool
occupied nothing = false
occupied (just key) = true

marked : Nat → List Nat → Bool
marked index [] = false
marked index (mark ∷ marks) = (index == mark) ∨ marked index marks

-- `fits`: every proposed slot is empty and not proposed earlier.
fits : Slots → Nat → (Nat → Maybe Key) → List Nat → List Key → Bool
fits slot displacement entries marks [] = true
fits slot displacement entries marks (key ∷ keys)
  with marked (slot displacement key) marks ∨ occupied (entries (slot displacement key))
... | true = false
... | false =
  fits slot displacement entries (slot displacement key ∷ marks) keys

commit : Slots → Nat → List Key → (Nat → Maybe Key) → Nat → Maybe Key
commit slot displacement [] entries = entries
commit slot displacement (key ∷ keys) entries =
  write (slot displacement key) key (commit slot displacement keys entries)

∨-false-left : ∀ left {right} → (left ∨ right) ≡ false → left ≡ false
∨-false-left false equal = refl

∨-false-right : ∀ left {right} → (left ∨ right) ≡ false → right ≡ false
∨-false-right false equal = equal

true≢false : true ≡ false → ⊥
true≢false ()

-- A slot is not written by a fitting group if it was marked or occupied.
not-proposed : ∀ slot displacement entries marks keys index →
  fits slot displacement entries marks keys ≡ true →
  (marked index marks ∨ occupied (entries index)) ≡ true →
  commit slot displacement keys entries index ≡ entries index
not-proposed slot displacement entries marks [] index fitting blocked = refl
not-proposed slot displacement entries marks (key ∷ keys) index fitting blocked
  with marked (slot displacement key) marks ∨
         occupied (entries (slot displacement key)) in free
... | false with index == slot displacement key in same-slot
...   | true rewrite ==-sound index (slot displacement key) same-slot =
  ⊥-elim (true≢false (trans (sym blocked) free))
...   | false =
  not-proposed slot displacement entries (slot displacement key ∷ marks) keys
    index fitting (widen blocked)
  where
  widen : (marked index marks ∨ occupied (entries index)) ≡ true →
    (marked index (slot displacement key ∷ marks) ∨
      occupied (entries index)) ≡ true
  widen was rewrite same-slot with marked index marks
  ... | true = refl
  ... | false = was

-- A key of a fitting group was not marked before the group was tried.
proposed-unmarked : ∀ slot displacement entries marks keys key → key ∈ keys →
  fits slot displacement entries marks keys ≡ true →
  marked (slot displacement key) marks ≡ false
proposed-unmarked slot displacement entries marks (key ∷ keys) key here fitting
  with marked (slot displacement key) marks ∨
         occupied (entries (slot displacement key)) in free
... | false = ∨-false-left (marked (slot displacement key) marks) free
... | true = ⊥-elim (true≢false (sym fitting))
proposed-unmarked slot displacement entries marks (other ∷ keys) key
  (there member) fitting
  with marked (slot displacement other) marks ∨
         occupied (entries (slot displacement other)) in free
... | true = ⊥-elim (true≢false (sym fitting))
... | false =
  ∨-false-right (slot displacement key == slot displacement other)
    (proposed-unmarked slot displacement entries (slot displacement other ∷ marks)
      keys key member fitting)

marks-head : ∀ index other marks → (index == other) ≡ true →
  marked index (other ∷ marks) ≡ true
marks-head index other marks equal rewrite equal = refl

-- Each key of a fitting group is held at its own proposed slot.
commit-holds : ∀ slot displacement entries marks keys key → key ∈ keys →
  fits slot displacement entries marks keys ≡ true →
  commit slot displacement keys entries (slot displacement key) ≡ just key
commit-holds slot displacement entries marks (key ∷ keys) key here fitting =
  write-same (slot displacement key) key (commit slot displacement keys entries)
commit-holds slot displacement entries marks (other ∷ keys) key (there member)
  fitting
  with marked (slot displacement other) marks ∨
         occupied (entries (slot displacement other)) in free
... | true = ⊥-elim (true≢false (sym fitting))
... | false with slot displacement key == slot displacement other in same-slot
...   | false =
  commit-holds slot displacement entries (slot displacement other ∷ marks)
    keys key member fitting
...   | true = ⊥-elim (true≢false (trans
        (sym (marks-head (slot displacement key) (slot displacement other) marks
          same-slot))
        (proposed-unmarked slot displacement entries
          (slot displacement other ∷ marks) keys key member fitting)))

data _⊎_ (A B : Set) : Set where
  left : A → A ⊎ B
  right : B → A ⊎ B

infixr 5 _++_
_++_ : List Key → List Key → List Key
[] ++ keys = keys
(key ∷ rest) ++ keys = key ∷ (rest ++ keys)

split-member : ∀ key before after → key ∈ (before ++ after) →
  (key ∈ before) ⊎ (key ∈ after)
split-member key [] after member = right member
split-member key (key ∷ before) after here = left here
split-member key (other ∷ before) after (there member)
  with split-member key before after member
... | left earlier = left (there earlier)
... | right later = right later

nothing≢just : ∀ {A : Set} {value : A} → nothing ≡ just value → ⊥
nothing≢just ()

-- A placed key does not lie in a vacant bucket.
outside-vacant : ∀ slot bucket stored key target →
  codes stored target ≡ vacant → Placed slot bucket stored key →
  (bucket key == target) ≡ false
outside-vacant slot bucket stored key target empty (placed index addressed held)
  with bucket key == target in inside
... | false = refl
... | true = ⊥-elim (nothing≢just (trans (sym (cong (λ code → address slot code key)
  (trans (cong (codes stored) (==-sound (bucket key) target inside)) empty)))
  addressed))

-- Placing a fitting group in a vacant bucket keeps every placed key placed
-- and places the whole group.
place-group : ∀ slot bucket codes entries target displacement earlier-keys group →
  (∀ key → key ∈ group → bucket key ≡ target) →
  codes target ≡ vacant →
  fits slot displacement entries [] group ≡ true →
  AllPlaced slot bucket (table codes entries) earlier-keys →
  AllPlaced slot bucket
    (table (update-code target (displaced displacement) codes)
      (commit slot displacement group entries))
    (earlier-keys ++ group)
place-group slot bucket codes entries target displacement earlier-keys group
  grouped empty fitting earlier key member
  with split-member key earlier-keys group member
... | left old with earlier key old
...   | placed index addressed held =
  placed index
    (trans (cong (λ code → address slot code key)
      (update-other target (displaced displacement) codes (bucket key)
        (outside-vacant slot bucket (table codes entries) key target empty
          (earlier key old))))
      addressed)
    (trans (not-proposed slot displacement entries [] group index fitting
      (cong (λ entry → false ∨ occupied entry) held))
      held)
place-group slot bucket codes entries target displacement earlier-keys group
  grouped empty fitting earlier key member
  | right new =
  placed (slot displacement key)
    (cong (λ code → address slot code key)
      (trans (cong (update-code target (displaced displacement) codes)
        (grouped key new))
        (update-same target (displaced displacement) codes)))
    (commit-holds slot displacement entries [] group key new fitting)

-- Placing a singleton in an empty slot of a vacant bucket does the same.
place-single : ∀ slot bucket codes entries target index key earlier-keys →
  bucket key ≡ target → codes target ≡ vacant → entries index ≡ nothing →
  AllPlaced slot bucket (table codes entries) earlier-keys →
  AllPlaced slot bucket
    (table (update-code target (single index) codes) (write index key entries))
    (key ∷ earlier-keys)
place-single slot bucket codes entries target index key earlier-keys
  grouped empty free earlier .key here =
  placed index
    (cong (λ code → address slot code key)
      (trans (cong (update-code target (single index) codes) grouped)
        (update-same target (single index) codes)))
    (write-same index key entries)
place-single slot bucket codes entries target index key earlier-keys
  grouped empty free earlier other (there old) with earlier other old
... | placed position addressed held =
  placed position
    (trans (cong (λ code → address slot code other)
      (update-other target (single index) codes (bucket other)
        (outside-vacant slot bucket (table codes entries) other target empty
          (earlier other old))))
      addressed)
    (trans (write-other index key entries position distinct) held)
  where
  distinct : (position == index) ≡ false
  distinct with position == index in same-slot
  ... | false = refl
  ... | true = ⊥-elim (nothing≢just (trans (sym (trans
    (cong entries (==-sound position index same-slot)) free)) held))

-- So after any sequence of such steps every placed key is found.
_ : ∀ slot bucket stored keys key → AllPlaced slot bucket stored keys →
  key ∈ keys → find slot bucket stored key ≡ true
_ = λ slot bucket stored keys key all member →
  placed-found slot bucket stored key (all key member)

------------------------------------------------------------------------
-- Serial-numbered marks act as a fresh set for each displacement

-- `layout` never clears `marks`. Each displacement tried by `seek` takes
-- the next value of `serial`, and `fits` reads a slot as proposed in this
-- attempt when `marks.(slot) = !serial`. The model below keeps the stamps
-- as a function from slots to serial numbers, runs the same checks as
-- `fits`, and proves that while every stamp is at most the last serial
-- used, the stamped search agrees with the fresh-list `fits` above for
-- every displacement in turn, failed attempts and their partial stamps
-- included. The probe budget, `Retry`, and the seeds are not modelled.

record Attempt : Set where
  constructor attempt
  field
    verdict : Bool
    trail : Nat → Nat

open Attempt using (verdict; trail)

choose : Bool → Nat → Nat → Nat
choose true chosen other = chosen
choose false chosen other = other

stamp : Nat → Nat → (Nat → Nat) → Nat → Nat
stamp target serial stamps index = choose (index == target) serial (stamps index)

serial-fits : Slots → Nat → (Nat → Maybe Key) → Nat → (Nat → Nat) →
  List Key → Attempt
serial-fits slot displacement entries serial stamps [] = attempt true stamps
serial-fits slot displacement entries serial stamps (key ∷ keys)
  with (stamps (slot displacement key) == serial) ∨
       occupied (entries (slot displacement key))
... | true = attempt false stamps
... | false =
  serial-fits slot displacement entries serial
    (stamp (slot displacement key) serial stamps) keys

-- The stamps that equal the serial are exactly the marks of the list model.
Agree : Nat → (Nat → Nat) → List Nat → Set
Agree serial stamps marks = ∀ index → (stamps index == serial) ≡ marked index marks

agree-stamp : ∀ serial stamps marks target → Agree serial stamps marks →
  Agree serial (stamp target serial stamps) (target ∷ marks)
agree-stamp serial stamps marks target agree index with index == target
... | true = ==-refl serial
... | false = agree index

serial-agrees : ∀ slot displacement entries serial stamps marks keys →
  Agree serial stamps marks →
  verdict (serial-fits slot displacement entries serial stamps keys) ≡
  fits slot displacement entries marks keys
serial-agrees slot displacement entries serial stamps marks [] agree = refl
serial-agrees slot displacement entries serial stamps marks (key ∷ keys) agree
  rewrite agree (slot displacement key)
  with marked (slot displacement key) marks ∨
       occupied (entries (slot displacement key))
... | true = refl
... | false =
  serial-agrees slot displacement entries serial
    (stamp (slot displacement key) serial stamps)
    (slot displacement key ∷ marks) keys
    (agree-stamp serial stamps marks (slot displacement key) agree)

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s below) = s≤s (≤-step below)

≡-≤ : ∀ {l m n} → l ≡ m → m ≤ n → l ≤ n
≡-≤ refl below = below

-- A stamp from an earlier serial never equals a later one.
earlier : ∀ {m n} → m ≤ n → (m == suc n) ≡ false
earlier {zero} z≤n = refl
earlier (s≤s below) = earlier below

Stamped : Nat → (Nat → Nat) → Set
Stamped serial stamps = ∀ index → stamps index ≤ serial

-- So stamps at or below the last serial are a fresh, empty set of marks.
fresh : ∀ serial stamps → Stamped serial stamps → Agree (suc serial) stamps []
fresh serial stamps stamped index = earlier (stamped index)

stamp-stamped : ∀ serial stamps target → Stamped serial stamps →
  Stamped serial (stamp target serial stamps)
stamp-stamped serial stamps target stamped index with index == target
... | true = ≤-refl serial
... | false = stamped index

-- An attempt, successful or not, stamps only with its own serial.
serial-stamped : ∀ slot displacement entries serial stamps keys →
  Stamped serial stamps →
  Stamped serial (trail (serial-fits slot displacement entries serial stamps keys))
serial-stamped slot displacement entries serial stamps [] stamped = stamped
serial-stamped slot displacement entries serial stamps (key ∷ keys) stamped
  with (stamps (slot displacement key) == serial) ∨
       occupied (entries (slot displacement key))
... | true = stamped
... | false =
  serial-stamped slot displacement entries serial
    (stamp (slot displacement key) serial stamps) keys
    (stamp-stamped serial stamps (slot displacement key) stamped)

lift : ∀ serial stamps → Stamped serial stamps → Stamped (suc serial) stamps
lift serial stamps stamped index = ≤-step (stamped index)

-- `seek` with fresh lists of marks: the first displacement that fits.
seek : Slots → (Nat → Maybe Key) → List Key → List Nat → Maybe Nat
seek slot entries keys [] = nothing
seek slot entries keys (displacement ∷ rest)
  with fits slot displacement entries [] keys
... | true = just displacement
... | false = seek slot entries keys rest

-- `seek` as implemented: one serial per displacement, stamps never cleared.
serial-seek : Slots → (Nat → Maybe Key) → List Key → Nat → (Nat → Nat) →
  List Nat → Maybe Nat
serial-seek slot entries keys serial stamps [] = nothing
serial-seek slot entries keys serial stamps (displacement ∷ rest)
  with serial-fits slot displacement entries (suc serial) stamps keys
... | attempt true after = just displacement
... | attempt false after = serial-seek slot entries keys (suc serial) after rest

-- Both searches choose the same displacement.
serial-seek-agrees : ∀ slot entries keys serial stamps displacements →
  Stamped serial stamps →
  serial-seek slot entries keys serial stamps displacements ≡
  seek slot entries keys displacements
serial-seek-agrees slot entries keys serial stamps [] stamped = refl
serial-seek-agrees slot entries keys serial stamps (displacement ∷ rest) stamped
  with serial-fits slot displacement entries (suc serial) stamps keys in run
... | attempt found after
  rewrite trans (sym (cong verdict run))
    (serial-agrees slot displacement entries (suc serial) stamps [] keys
      (fresh serial stamps stamped))
  with fits slot displacement entries [] keys
... | true = refl
... | false =
  serial-seek-agrees slot entries keys (suc serial) after rest
    λ index → ≡-≤ (cong (λ result → trail result index) (sym run))
      (serial-stamped slot displacement entries (suc serial) stamps keys
        (lift serial stamps stamped) index)

------------------------------------------------------------------------
-- Masked and shifted words stay inside the tables

-- `find_slice` reads `buckets` and `slots` with an unchecked `get`. The
-- bucket is `mixed land (Iarray.length buckets - 1)`, where the length is
-- `1 lsl k`, and a displaced slot is `Hash.int … lsr slot_shift`, where
-- `slot_shift = Sys.int_size - slot_bits` and `slots` has `1 lsl slot_bits`
-- entries. The model is a machine word as its bits, least significant
-- first, whatever its sign, with `land` bitwise and `lsr` a logical shift.
-- It proves that masking with k low ones gives a value below 2^k, that a
-- mask of k low ones is 2^k - 1, and that shifting an n-bit word right by
-- n - b gives a value below 2^b. It does not model the hash functions or
-- show that OCaml's operators are these bit operations; the conformance
-- test checks the bounds on edge words at every width.

data Word : Nat → Set where
  [] : Word zero
  _∷_ : ∀ {n} → Bool → Word n → Word (suc n)

open import Agda.Builtin.Nat using (_+_) renaming (_-_ to _∸_)

bit : Bool → Nat
bit true = 1
bit false = 0

word-value : ∀ {n} → Word n → Nat
word-value [] = 0
word-value (b ∷ w) = bit b + (word-value w + word-value w)

pow2 : Nat → Nat
pow2 zero = 1
pow2 (suc n) = pow2 n + pow2 n

infix 4 _<_
_<_ : Nat → Nat → Set
m < n = suc m ≤ n

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-zero : ∀ m → m + zero ≡ m
+-zero zero = refl
+-zero (suc m) = cong suc (+-zero m)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n below = z≤n
≤-trans (s≤s below) (s≤s above) = s≤s (≤-trans below above)

+-mono : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono {zero} {b} z≤n other = ≤-trans other (≤-plus b)
  where
  ≤-plus : ∀ b {d} → d ≤ b + d
  ≤-plus zero = ≤-refl _
  ≤-plus (suc b) = ≤-step (≤-plus b)
+-mono (s≤s one) other = s≤s (+-mono one other)

-- One more bit doubles the range.
doubled : ∀ b v p → v < p → bit b + (v + v) < p + p
doubled false v p below =
  ≤-trans (≤-step (≤-refl (suc (v + v))))
    (≡-≤ (cong suc (sym (+-suc v v))) (+-mono below below))
doubled true v p below =
  ≡-≤ (cong suc (sym (+-suc v v))) (+-mono below below)

-- Every n-bit word is below 2^n.
word-below : ∀ {n} (w : Word n) → word-value w < pow2 n
word-below [] = s≤s z≤n
word-below (b ∷ w) = doubled b (word-value w) _ (word-below w)

land : ∀ {n} → Word n → Word n → Word n
land [] [] = []
land (a ∷ as) (b ∷ bs) = (a ∧ b) ∷ land as bs

-- k low ones in an n-bit word.
ones : (k n : Nat) → Word n
ones k zero = []
ones zero (suc n) = false ∷ ones zero n
ones (suc k) (suc n) = true ∷ ones k n

∧-true : ∀ b → (b ∧ true) ≡ b
∧-true true = refl
∧-true false = refl

zeros : ∀ {n} (w : Word n) → word-value (land w (ones zero n)) ≡ 0
zeros [] = refl
zeros (true ∷ w) rewrite zeros w = refl
zeros (false ∷ w) rewrite zeros w = refl

-- `x land (2^k - 1)` is below 2^k: the bucket index is inside `buckets`.
masked-below : ∀ k {n} (w : Word n) → k ≤ n →
  word-value (land w (ones k n)) < pow2 k
masked-below zero w fits = ≡-≤ (cong suc (zeros w)) (≤-refl 1)
masked-below (suc k) (b ∷ w) (s≤s fits) rewrite ∧-true b =
  doubled b _ (pow2 k) (masked-below k w fits)

-- The mask `Iarray.length buckets - 1` with length 2^k is k low ones.
ones-value : ∀ k n → k ≤ n → suc (word-value (ones k n)) ≡ pow2 k
ones-value zero n fits = cong suc (no-ones n)
  where
  no-ones : ∀ n → word-value (ones zero n) ≡ 0
  no-ones zero = refl
  no-ones (suc n) rewrite no-ones n = refl
ones-value (suc k) (suc n) (s≤s fits) =
  trans (cong suc (sym (+-suc v v))) (cong (λ p → p + p) (ones-value k n fits))
  where
  v = word-value (ones k n)

-- Logical shift right by one: drop the low bit, fill the top with zero.
fill : ∀ {n} → Word n → Word (suc n)
fill [] = false ∷ []
fill (b ∷ w) = b ∷ fill w

shift : ∀ {n} → Word n → Word n
shift [] = []
shift (b ∷ w) = fill w

lsr : ∀ {n} → Nat → Word n → Word n
lsr zero w = w
lsr (suc s) w = lsr s (shift w)

-- The value of the bits from position s up.
above : ∀ {n} → Nat → Word n → Nat
above zero w = word-value w
above (suc s) [] = 0
above (suc s) (b ∷ w) = above s w

above-below : ∀ {n} s (w : Word n) → above s w < pow2 (n ∸ s)
above-below zero w = word-below w
above-below (suc s) [] = s≤s z≤n
above-below (suc s) (b ∷ w) = above-below s w

fill-value : ∀ {n} (w : Word n) → word-value (fill w) ≡ word-value w
fill-value [] = refl
fill-value (b ∷ w) rewrite fill-value w = refl

above-empty : ∀ s → above s [] ≡ 0
above-empty zero = refl
above-empty (suc s) = refl

above-fill : ∀ {n} s (w : Word n) → above s (fill w) ≡ above s w
above-fill zero w = fill-value w
above-fill (suc s) [] = above-empty s
above-fill (suc s) (b ∷ w) = above-fill s w

lsr-above : ∀ {n} s (w : Word n) → word-value (lsr s w) ≡ above s w
lsr-above zero w = refl
lsr-above (suc s) [] = trans (lsr-above s []) (above-empty s)
lsr-above (suc s) (b ∷ w) = trans (lsr-above s (fill w)) (above-fill s w)

∸-∸ : ∀ n b → b ≤ n → n ∸ (n ∸ b) ≡ b
∸-∸ n zero z≤n = n∸n n
  where
  n∸n : ∀ n → n ∸ n ≡ 0
  n∸n zero = refl
  n∸n (suc n) = n∸n n
∸-∸ (suc n) (suc b) (s≤s fits) = trans (∸-suc n (n ∸ b) (∸-≤ n b)) (cong suc (∸-∸ n b fits))
  where
  ∸-≤ : ∀ n b → n ∸ b ≤ n
  ∸-≤ n zero = ≤-refl n
  ∸-≤ zero (suc b) = z≤n
  ∸-≤ (suc n) (suc b) = ≤-step (∸-≤ n b)
  ∸-suc : ∀ n m → m ≤ n → suc n ∸ m ≡ suc (n ∸ m)
  ∸-suc n zero below = refl
  ∸-suc (suc n) (suc m) (s≤s below) = ∸-suc n m below

-- `x lsr (int_size - b)` is below 2^b: the slot index is inside `slots`.
shifted-below : ∀ {n} (w : Word n) b → b ≤ n → word-value (lsr (n ∸ b) w) < pow2 b
shifted-below {n} w b fits =
  ≡-≤ (cong suc (lsr-above (n ∸ b) w))
    (≤-trans (above-below (n ∸ b) w) (≡-≤ (cong pow2 (∸-∸ n b fits)) (≤-refl _)))

------------------------------------------------------------------------
-- Bucket mixing keeps every fingerprint bit

-- `bucket_index` masks `fingerprint lxor (fingerprint lsr (Sys.int_size /
-- 2))`. The model extends the word model with a bitwise `lxor` and proves
-- that this mixing step loses no information: with a shift h and an n-bit
-- word where n ≤ 3h, `y lxor (y lsr h) lxor (y lsr 2h)` recovers the
-- fingerprint. On 63-bit OCaml ints h = 31 and 63 ≤ 93, so distinct
-- fingerprints give distinct mixed words and two keys share a bucket only
-- through the mask. The proof uses that `lsr` distributes over `lxor`, that
-- shifts compose by addition, and that shifting by at least n clears the
-- word. It does not model the hash function or the mask's choice of bits,
-- and it assumes OCaml's `lxor` and `lsr` are these bitwise operations;
-- the conformance test checks the inverse on edge words.

_⊕_ : Bool → Bool → Bool
true ⊕ b = not b
  where
  not : Bool → Bool
  not true = false
  not false = true
false ⊕ b = b

lxor : ∀ {n} → Word n → Word n → Word n
lxor [] [] = []
lxor (a ∷ as) (b ∷ bs) = (a ⊕ b) ∷ lxor as bs

mix : ∀ {n} → Nat → Word n → Word n
mix h w = lxor w (lsr h w)

unmix : ∀ {n} → Nat → Word n → Word n
unmix h y = lxor (lxor y (lsr h y)) (lsr (h + h) y)

blank : ∀ n → Word n
blank n = ones zero n

cong₂ : ∀ {A B C : Set} (f : A → B → C) {a b c d} → a ≡ b → c ≡ d → f a c ≡ f b d
cong₂ f refl refl = refl

⊕-assoc : ∀ a b c → ((a ⊕ b) ⊕ c) ≡ (a ⊕ (b ⊕ c))
⊕-assoc true true c = ⊕-not c
  where
  ⊕-not : ∀ c → c ≡ (true ⊕ (true ⊕ c))
  ⊕-not true = refl
  ⊕-not false = refl
⊕-assoc true false c = refl
⊕-assoc false b c = refl

⊕-self : ∀ a → (a ⊕ a) ≡ false
⊕-self true = refl
⊕-self false = refl

⊕-false : ∀ a → (a ⊕ false) ≡ a
⊕-false true = refl
⊕-false false = refl

lxor-assoc : ∀ {n} (a b c : Word n) → lxor (lxor a b) c ≡ lxor a (lxor b c)
lxor-assoc [] [] [] = refl
lxor-assoc (a ∷ as) (b ∷ bs) (c ∷ cs) = cong₂ _∷_ (⊕-assoc a b c) (lxor-assoc as bs cs)

lxor-self : ∀ {n} (a : Word n) → lxor a a ≡ blank n
lxor-self [] = refl
lxor-self (a ∷ as) = cong₂ _∷_ (⊕-self a) (lxor-self as)

lxor-blank : ∀ {n} (a : Word n) → lxor a (blank n) ≡ a
lxor-blank [] = refl
lxor-blank (a ∷ as) = cong₂ _∷_ (⊕-false a) (lxor-blank as)

blank-lxor : ∀ {n} (a : Word n) → lxor (blank n) a ≡ a
blank-lxor [] = refl
blank-lxor (a ∷ as) = cong (a ∷_) (blank-lxor as)

fill-lxor : ∀ {n} (a b : Word n) → fill (lxor a b) ≡ lxor (fill a) (fill b)
fill-lxor [] [] = refl
fill-lxor (a ∷ as) (b ∷ bs) = cong ((a ⊕ b) ∷_) (fill-lxor as bs)

shift-lxor : ∀ {n} (a b : Word n) → shift (lxor a b) ≡ lxor (shift a) (shift b)
shift-lxor [] [] = refl
shift-lxor (a ∷ as) (b ∷ bs) = fill-lxor as bs

lsr-lxor : ∀ {n} s (a b : Word n) → lsr s (lxor a b) ≡ lxor (lsr s a) (lsr s b)
lsr-lxor zero a b = refl
lsr-lxor (suc s) a b = trans (cong (lsr s) (shift-lxor a b)) (lsr-lxor s (shift a) (shift b))

lsr-lsr : ∀ {n} s t (w : Word n) → lsr t (lsr s w) ≡ lsr (s + t) w
lsr-lsr zero t w = refl
lsr-lsr (suc s) t w = lsr-lsr s t (shift w)

shift-fill : ∀ {n} (w : Word n) → shift (fill w) ≡ fill (shift w)
shift-fill [] = refl
shift-fill (b ∷ w) = refl

lsr-fill : ∀ {n} s (w : Word n) → lsr s (fill w) ≡ fill (lsr s w)
lsr-fill zero w = refl
lsr-fill (suc s) w = trans (cong (lsr s) (shift-fill w)) (lsr-fill s (shift w))

shift-blank : ∀ n → shift (blank n) ≡ blank n
shift-blank zero = refl
shift-blank (suc n) = fill-blank n
  where
  fill-blank : ∀ n → fill (blank n) ≡ blank (suc n)
  fill-blank zero = refl
  fill-blank (suc n) = cong (false ∷_) (fill-blank n)

lsr-blank : ∀ s n → lsr s (blank n) ≡ blank n
lsr-blank zero n = refl
lsr-blank (suc s) n = trans (cong (lsr s) (shift-blank n)) (lsr-blank s n)

-- Shifting an n-bit word by n clears it.
lsr-width : ∀ {n} (w : Word n) → lsr n w ≡ blank n
lsr-width [] = refl
lsr-width {suc n} (b ∷ w) =
  trans (lsr-fill n w) (trans (cong fill (lsr-width w)) (shift-blank (suc n)))

-- Shifting by at least the width clears the word.
split : ∀ m k → m ≤ k → Σ Nat (λ t → k ≡ m + t)
split zero k z≤n = k , refl
split (suc m) (suc k) (s≤s below) with split m k below
... | t , equal = t , cong suc equal

lsr-past : ∀ {n} s (w : Word n) → n ≤ s → lsr s w ≡ blank n
lsr-past {n} s w wide with split n s wide
... | t , refl = trans (sym (lsr-lsr n t w)) (trans (cong (lsr t) (lsr-width w)) (lsr-blank t n))

-- `unmix` inverts the bucket mixing whenever n ≤ 3h.
unmix-mix : ∀ {n} h (w : Word n) → n ≤ (h + h) + h → unmix h (mix h w) ≡ w
unmix-mix {n} h x wide =
  trans (cong₂ (λ a b → lxor (lxor (lxor x l1) a) b) once twice)
    (trans (cong (λ a → lxor a (lxor l2 (blank n))) collapse)
      (trans (cong (lxor (lxor x l2)) (lxor-blank l2))
        (trans (lxor-assoc x l2 l2) (trans (cong (lxor x) (lxor-self l2)) (lxor-blank x)))))
  where
  l1 = lsr h x
  l2 = lsr (h + h) x
  once : lsr h (lxor x l1) ≡ lxor l1 l2
  once = trans (lsr-lxor h x l1) (cong (lxor l1) (lsr-lsr h h x))
  twice : lsr (h + h) (lxor x l1) ≡ lxor l2 (blank n)
  twice = trans (lsr-lxor (h + h) x l1)
    (cong (lxor l2) (trans (lsr-lsr h (h + h) x) (lsr-past (h + (h + h)) x
      (≡-≤ refl (≤-trans wide (≡-≤ (+-assoc h h h) (≤-refl _)))))))
    where
    +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
    +-assoc zero b c = refl
    +-assoc (suc a) b c = cong suc (+-assoc a b c)
  collapse : lxor (lxor x l1) (lxor l1 l2) ≡ lxor x l2
  collapse = trans (lxor-assoc x l1 (lxor l1 l2))
    (cong (lxor x) (trans (sym (lxor-assoc l1 l1 l2))
      (trans (cong (λ a → lxor a l2) (lxor-self l1)) (blank-lxor l2))))

-- Hence mixing is injective: equal mixed words come from equal fingerprints.
mix-injective : ∀ {n} h (a b : Word n) → n ≤ (h + h) + h → mix h a ≡ mix h b → a ≡ b
mix-injective h a b wide equal =
  trans (sym (unmix-mix h a wide)) (trans (cong (unmix h) equal) (unmix-mix h b wide))

------------------------------------------------------------------------
-- Admission: the key limits and the duplicate scan of `build`

-- `build` refuses an input before placing anything: more than max_keys
-- keys, then, key by key in input order, a key longer than max_key_bytes
-- or one that would bring the total past max_total_bytes, and finally, over
-- the keys sorted by String.compare, a key equal to its predecessor. The
-- model reads keys through their lengths in input order and their
-- identities in sorted order. It does not model the sort itself.

open import Agda.Builtin.Nat using () renaming (_<_ to _<ᵇ_)

data Refusal : Set where
  too-many-keys key-too-long too-many-key-bytes : Refusal
  duplicate : Nat → Refusal

data Admitted : Set where
  admitted : Admitted
  refused : Refusal → Admitted

if_then_else_ : ∀ {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

if-true : ∀ {A : Set} {b} {x y : A} → b ≡ true → (if b then x else y) ≡ x
if-true refl = refl

if-false : ∀ {A : Set} {b} {x y : A} → b ≡ false → (if b then x else y) ≡ y
if-false refl = refl

decide : ∀ {A : Set} (b : Bool) → (b ≡ true → A) → (b ≡ false → A) → A
decide true t f = t refl
decide false t f = f refl

refused≢admitted : ∀ {r} → refused r ≡ admitted → ⊥
refused≢admitted ()

count-keys : List Nat → Nat
count-keys [] = zero
count-keys (_ ∷ xs) = suc (count-keys xs)

total : List Nat → Nat
total [] = zero
total (l ∷ ls) = l + total ls

-- The Bool comparison against the inductive order.
<ᵇ-false : ∀ m n → (m <ᵇ n) ≡ false → n ≤ m
<ᵇ-false m zero p = z≤n
<ᵇ-false zero (suc n) ()
<ᵇ-false (suc m) (suc n) p = s≤s (<ᵇ-false m n p)

≤-<ᵇ : ∀ {m n} → n ≤ m → (m <ᵇ n) ≡ false
≤-<ᵇ {m} {zero} z≤n = refl
≤-<ᵇ (s≤s p) = ≤-<ᵇ p

-- What remains below a limit: l fits in max - t exactly when t + l fits
-- in max, for t ≤ max.
remaining : ∀ {t max} l → t ≤ max → l ≤ max ∸ t → t + l ≤ max
remaining {zero} {max} l z≤n le = le
remaining {suc t} {suc max} l (s≤s tm) le = s≤s (remaining l tm le)

remaining⁻¹ : ∀ t {max} l → t + l ≤ max → l ≤ max ∸ t
remaining⁻¹ zero l le = le
remaining⁻¹ (suc t) {suc max} l (s≤s le) = remaining⁻¹ t l le

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

≤-+ : ∀ a b → a ≤ a + b
≤-+ zero b = z≤n
≤-+ (suc a) b = s≤s (≤-+ a b)

subst-≤ : ∀ {a b c} → a ≡ b → a ≤ c → b ≤ c
subst-≤ refl le = le

data All (P : Nat → Set) : List Nat → Set where
  [] : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

infixr 2 _×_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

module Admission (max-keys max-key-bytes max-total-bytes : Nat) where

  -- The length pass. [t] is the byte count so far. Comparing a length
  -- with what remains, max_total_bytes - t, keeps the running total within
  -- the limit before every comparison.
  lengths : Nat → List Nat → Admitted
  lengths t [] = admitted
  lengths t (l ∷ ls) =
    if max-key-bytes <ᵇ l then refused key-too-long
    else (if (max-total-bytes ∸ t) <ᵇ l then refused too-many-key-bytes
          else lengths (t + l) ls)

  Fits : Nat → Set
  Fits l = l ≤ max-key-bytes

  -- Every key within its limit and the total within its limit pass.
  lengths-admit : ∀ t ls → All Fits ls → t + total ls ≤ max-total-bytes →
    lengths t ls ≡ admitted
  lengths-admit t [] fits le = refl
  lengths-admit t (l ∷ ls) (fit ∷ rest) le =
    trans (if-false (≤-<ᵇ fit))
      (trans (if-false (≤-<ᵇ (remaining⁻¹ t l (≤-trans (≤-+ (t + l) (total ls)) le′))))
        (lengths-admit (t + l) ls rest le′))
    where
    le′ : (t + l) + total ls ≤ max-total-bytes
    le′ = subst-≤ (sym (+-assoc t l (total ls))) le

  -- And nothing else passes: an admitted input has every key within its
  -- limit and the total within its limit.
  lengths-sound : ∀ t ls → t ≤ max-total-bytes → lengths t ls ≡ admitted →
    All Fits ls × (t + total ls ≤ max-total-bytes)
  lengths-sound t [] tm p = [] , subst-≤ (sym (+-zero t)) tm
  lengths-sound t (l ∷ ls) tm p =
    decide (max-key-bytes <ᵇ l)
      (λ long → ⊥-elim (refused≢admitted (trans (sym (if-true long)) p)))
      λ short → decide ((max-total-bytes ∸ t) <ᵇ l)
        (λ over → ⊥-elim (refused≢admitted
          (trans (sym (trans (if-false short) (if-true over))) p)))
        λ within → step short within
          (lengths-sound (t + l) ls
            (remaining l tm (<ᵇ-false _ _ within))
            (trans (sym (trans (if-false short) (if-false within))) p))
    where
    step : (max-key-bytes <ᵇ l) ≡ false → ((max-total-bytes ∸ t) <ᵇ l) ≡ false →
      All Fits ls × ((t + l) + total ls ≤ max-total-bytes) →
      All Fits (l ∷ ls) × (t + total (l ∷ ls) ≤ max-total-bytes)
    step short within (fits , le) =
      (<ᵇ-false _ _ short ∷ fits) , subst-≤ (+-assoc t l (total ls)) le

  -- The scan after sorting: the first key equal to its predecessor.
  repeated : List Nat → Maybe Nat
  repeated [] = nothing
  repeated (x ∷ []) = nothing
  repeated (x ∷ y ∷ ys) = if y == x then just y else repeated (y ∷ ys)

  -- `build` checks the count, then the lengths, then duplicates.
  after-lengths : Admitted → Maybe Nat → Admitted
  after-lengths admitted nothing = admitted
  after-lengths admitted (just key) = refused (duplicate key)
  after-lengths (refused r) found = refused r

  admit : List Nat → List Nat → Admitted
  admit ls sorted =
    if max-keys <ᵇ count-keys ls then refused too-many-keys
    else after-lengths (lengths 0 ls) (repeated sorted)

  -- Sorted keys, keys that are pairwise distinct, and a key that occurs at
  -- least twice.
  data Sorted : List Nat → Set where
    none : Sorted []
    one : ∀ x → Sorted (x ∷ [])
    more : ∀ {x y ys} → x ≤ y → Sorted (y ∷ ys) → Sorted (x ∷ y ∷ ys)

  data Strict : List Nat → Set where
    none : Strict []
    one : ∀ x → Strict (x ∷ [])
    more : ∀ {x y ys} → x < y → Strict (y ∷ ys) → Strict (x ∷ y ∷ ys)

  data Fresh (x : Nat) : List Nat → Set where
    [] : Fresh x []
    _∷_ : ∀ {y ys} → (x ≡ y → ⊥) → Fresh x ys → Fresh x (y ∷ ys)

  data Distinct : List Nat → Set where
    [] : Distinct []
    _∷_ : ∀ {x xs} → Fresh x xs → Distinct xs → Distinct (x ∷ xs)

  data _∈ⁿ_ (k : Nat) : List Nat → Set where
    here : ∀ {xs} → k ∈ⁿ (k ∷ xs)
    there : ∀ {x xs} → k ∈ⁿ xs → k ∈ⁿ (x ∷ xs)

  data Twice (k : Nat) : List Nat → Set where
    here : ∀ {xs} → k ∈ⁿ xs → Twice k (k ∷ xs)
    there : ∀ {x xs} → Twice k xs → Twice k (x ∷ xs)

  -- A reported duplicate occurs at least twice, sorted or not.
  repeated-sound : ∀ xs {k} → repeated xs ≡ just k → Twice k xs
  repeated-sound [] ()
  repeated-sound (x ∷ []) ()
  repeated-sound (x ∷ y ∷ ys) p =
    decide (y == x)
      (λ same → adjacent (==-sound y x same)
        (trans (sym (if-true same)) p))
      λ differ → there (repeated-sound (y ∷ ys)
        (trans (sym (if-false differ)) p))
    where
    adjacent : ∀ {k} → y ≡ x → just y ≡ just k → Twice k (x ∷ y ∷ ys)
    adjacent refl refl = here here

  fresh-absent : ∀ {k xs} → Fresh k xs → k ∈ⁿ xs → ⊥
  fresh-absent (differ ∷ rest) here = differ refl
  fresh-absent (differ ∷ rest) (there p) = fresh-absent rest p

  twice-not-distinct : ∀ {k xs} → Twice k xs → Distinct xs → ⊥
  twice-not-distinct (here p) (fresh ∷ rest) = fresh-absent fresh p
  twice-not-distinct (there p) (fresh ∷ rest) = twice-not-distinct p rest

  -- So distinct keys never report a duplicate.
  distinct-unrepeated : ∀ xs → Distinct xs → repeated xs ≡ nothing
  distinct-unrepeated xs d = settle (repeated xs) refl
    where
    settle : (m : Maybe Nat) → repeated xs ≡ m → m ≡ nothing
    settle nothing p = refl
    settle (just k) p = ⊥-elim (twice-not-distinct (repeated-sound xs p) d)

  -- On sorted keys the adjacent scan is complete: when it reports nothing,
  -- the keys increase strictly and so are distinct.
  ≤-differ : ∀ {x y} → x ≤ y → (y == x) ≡ false → x < y
  ≤-differ {zero} {zero} z≤n ()
  ≤-differ {zero} {suc y} z≤n p = s≤s z≤n
  ≤-differ (s≤s le) p = s≤s (≤-differ le p)

  increasing : ∀ xs → Sorted xs → repeated xs ≡ nothing → Strict xs
  increasing [] none p = none
  increasing (x ∷ []) (one x) p = one x
  increasing (x ∷ y ∷ ys) (more le sorted) p =
    decide (y == x)
      (λ same → ⊥-elim (nothing≢just (trans (sym p) (if-true same))))
      λ differ → more (≤-differ le differ)
        (increasing (y ∷ ys) sorted (trans (sym (if-false differ)) p))

  <-irrefl : ∀ {x y} → x < y → x ≡ y → ⊥
  <-irrefl {suc x} (s≤s lt) refl = <-irrefl lt refl

  -- Below every later key, so different from each.
  below-fresh : ∀ {x y ys} → x < y → Strict (y ∷ ys) → Fresh x (y ∷ ys)
  below-fresh {x} {y} {[]} lt (one y) = (<-irrefl lt) ∷ []
  below-fresh {x} {y} {z ∷ zs} lt (more yz rest) =
    (<-irrefl lt) ∷ below-fresh (≤-trans lt (≤-step′ yz)) rest
    where
    ≤-step′ : ∀ {m n} → m < n → m ≤ n
    ≤-step′ (s≤s z≤n) = z≤n
    ≤-step′ (s≤s (s≤s le)) = s≤s (≤-step′ (s≤s le))

  strict-distinct : ∀ xs → Strict xs → Distinct xs
  strict-distinct [] none = []
  strict-distinct (x ∷ []) (one x) = [] ∷ []
  strict-distinct (x ∷ y ∷ ys) (more lt rest) =
    below-fresh lt rest ∷ strict-distinct (y ∷ ys) rest

  sorted-unrepeated : ∀ xs → Sorted xs → repeated xs ≡ nothing → Distinct xs
  sorted-unrepeated xs sorted p = strict-distinct xs (increasing xs sorted p)

  -- `build` admits exactly the inputs within all three limits whose sorted
  -- keys are distinct.
  Within : List Nat → List Nat → Set
  Within ls sorted =
    (count-keys ls ≤ max-keys) × (All Fits ls ×
      ((total ls ≤ max-total-bytes) × Distinct sorted))

  admit-complete : ∀ ls sorted → Within ls sorted → admit ls sorted ≡ admitted
  admit-complete ls sorted (few , (fits , (small , distinct))) =
    trans (if-false (≤-<ᵇ few))
      (trans (cong (λ a → after-lengths a (repeated sorted))
                (lengths-admit 0 ls fits small))
        (cong (after-lengths admitted) (distinct-unrepeated sorted distinct)))

  admit-sound : ∀ ls sorted → Sorted sorted → admit ls sorted ≡ admitted →
    Within ls sorted
  admit-sound ls sorted ordered p =
    decide (max-keys <ᵇ count-keys ls)
      (λ many → ⊥-elim (refused≢admitted (trans (sym (if-true many)) p)))
      λ few → passed few (lengths 0 ls) refl (repeated sorted) refl
        (trans (sym (if-false few)) p)
    where
    passed : (max-keys <ᵇ count-keys ls) ≡ false →
      (a : Admitted) → lengths 0 ls ≡ a → (m : Maybe Nat) → repeated sorted ≡ m →
      after-lengths (lengths 0 ls) (repeated sorted) ≡ admitted → Within ls sorted
    passed few admitted la nothing rm q =
      pack (lengths-sound 0 ls z≤n la)
      where
      pack : All Fits ls × (0 + total ls ≤ max-total-bytes) → Within ls sorted
      pack (fits , small) =
        <ᵇ-false _ _ few , (fits , (small , sorted-unrepeated sorted ordered rm))
    passed few admitted la (just k) rm q
      rewrite la | rm = ⊥-elim (refused≢admitted q)
    passed few (refused r) la m rm q
      rewrite la = ⊥-elim (refused≢admitted q)

  -- `build` sorts a copy with Array.sort and String.compare, whose contract
  -- is a sorted permutation of its input. Distinctness does not depend on
  -- the order, so the adjacent scan over any sorted permutation reports a
  -- duplicate exactly when the input has one.
  data Perm : List Nat → List Nat → Set where
    stop : Perm [] []
    skip : ∀ x {xs ys} → Perm xs ys → Perm (x ∷ xs) (x ∷ ys)
    swap : ∀ x y {xs ys} → Perm xs ys → Perm (x ∷ y ∷ xs) (y ∷ x ∷ ys)
    chain : ∀ {xs ys zs} → Perm xs ys → Perm ys zs → Perm xs zs

  perm-sym : ∀ {xs ys} → Perm xs ys → Perm ys xs
  perm-sym stop = stop
  perm-sym (skip x p) = skip x (perm-sym p)
  perm-sym (swap x y p) = swap y x (perm-sym p)
  perm-sym (chain p q) = chain (perm-sym q) (perm-sym p)

  bump : Bool → Nat → Nat
  bump true n = suc n
  bump false n = n

  occurrences : Nat → List Nat → Nat
  occurrences k [] = zero
  occurrences k (x ∷ xs) = bump (x == k) (occurrences k xs)

  bump-commute : ∀ a c n → bump a (bump c n) ≡ bump c (bump a n)
  bump-commute true true n = refl
  bump-commute true false n = refl
  bump-commute false true n = refl
  bump-commute false false n = refl

  occurrences-perm : ∀ k {xs ys} → Perm xs ys → occurrences k xs ≡ occurrences k ys
  occurrences-perm k stop = refl
  occurrences-perm k (skip x p) = cong (bump (x == k)) (occurrences-perm k p)
  occurrences-perm k (swap x y {xs} {ys} p) =
    trans (bump-commute (x == k) (y == k) (occurrences k xs))
      (cong (λ n → bump (y == k) (bump (x == k) n)) (occurrences-perm k p))
  occurrences-perm k (chain p q) = trans (occurrences-perm k p) (occurrences-perm k q)

  -- Distinct keys occur at most once each, and conversely.
  fresh-none : ∀ {x xs} → Fresh x xs → occurrences x xs ≡ zero
  fresh-none [] = refl
  fresh-none {x} {y ∷ ys} (differ ∷ rest) =
    decide (y == x)
      (λ same → ⊥-elim (differ (sym (==-sound y x same))))
      (λ other → trans (cong (λ b → bump b (occurrences x ys)) other) (fresh-none rest))

  none-fresh : ∀ x xs → occurrences x xs ≡ zero → Fresh x xs
  none-fresh x [] p = []
  none-fresh x (y ∷ ys) p =
    decide (y == x)
      (λ same → ⊥-elim (zero≢suc (trans (sym p) (cong (λ b → bump b (occurrences x ys)) same))))
      (λ other → (λ eq → true≢false (trans (sym (eq-true eq)) other))
        ∷ none-fresh x ys (trans (sym (cong (λ b → bump b (occurrences x ys)) other)) p))
    where
    zero≢suc : ∀ {n} → zero ≡ suc n → ⊥
    zero≢suc ()
    eq-true : x ≡ y → (y == x) ≡ true
    eq-true refl = ==-refl x

  AtMostOnce : List Nat → Set
  AtMostOnce xs = ∀ k → occurrences k xs ≤ 1

  distinct-once : ∀ {xs} → Distinct xs → AtMostOnce xs
  distinct-once [] k = z≤n
  distinct-once {x ∷ xs} (fresh ∷ rest) k =
    decide (x == k)
      (λ same → subst-≤′ (cong (λ b → bump b (occurrences k xs)) same)
        (s≤s (≤-trans (≡-≤′ (trans (cong (λ m → occurrences m xs) (sym (==-sound x k same))) (fresh-none fresh))) z≤n)))
      (λ other → subst-≤′ (cong (λ b → bump b (occurrences k xs)) other) (distinct-once rest k))
    where
    subst-≤′ : ∀ {m n o} → m ≡ n → n ≤ o → m ≤ o
    subst-≤′ refl p = p
    ≡-≤′ : ∀ {m n} → m ≡ n → m ≤ n
    ≡-≤′ {m} refl = ≤-refl m

  once-distinct : ∀ xs → AtMostOnce xs → Distinct xs
  once-distinct [] once = []
  once-distinct (x ∷ xs) once =
    none-fresh x xs (squeeze (≤-trans (≡-≤′ (sym (cong (λ b → bump b (occurrences x xs)) (==-refl x))))
        (once x)))
      ∷ once-distinct xs (λ k → ≤-trans (grows (x == k) (occurrences k xs)) (once k))
    where
    ≡-≤′ : ∀ {m n} → m ≡ n → m ≤ n
    ≡-≤′ {m} refl = ≤-refl m
    grows : ∀ b n → n ≤ bump b n
    grows true n = ≤-step (≤-refl n)
    grows false n = ≤-refl n
    squeeze : ∀ {n} → suc n ≤ 1 → n ≡ zero
    squeeze (s≤s z≤n) = refl

  distinct-perm : ∀ {xs ys} → Perm xs ys → Distinct xs → Distinct ys
  distinct-perm {xs} {ys} p d =
    once-distinct ys (λ k → ≤-trans (≡-≤′ (sym (occurrences-perm k p))) (distinct-once d k))
    where
    ≡-≤′ : ∀ {m n} → m ≡ n → m ≤ n
    ≡-≤′ {m} refl = ≤-refl m

  -- So `build` admits exactly the inputs within the limits whose keys are
  -- distinct, whatever their order: the sort only lets the scan see
  -- duplicates side by side.
  admit-input-complete : ∀ ls input sorted → Perm input sorted →
    (count-keys ls ≤ max-keys) → All Fits ls → total ls ≤ max-total-bytes →
    Distinct input → admit ls sorted ≡ admitted
  admit-input-complete ls input sorted p few fits small d =
    admit-complete ls sorted (few , (fits , (small , distinct-perm p d)))

  admit-input-sound : ∀ ls input sorted → Perm input sorted → Sorted sorted →
    admit ls sorted ≡ admitted → Distinct input
  admit-input-sound ls input sorted p ordered ok = from (admit-sound ls sorted ordered ok)
    where
    from : Within ls sorted → Distinct input
    from (few , (fits , (small , d))) = distinct-perm (perm-sym p) d

-- The documented limits: 4,096 bytes per key and 1 MiB in total. 256 keys
-- of 4,096 bytes fill the total exactly; one more byte is refused.
module Documented = Admission 32768 4096 1048576

replicate-n : Nat → Nat → List Nat
replicate-n zero x = []
replicate-n (suc n) x = x ∷ replicate-n n x

_++ⁿ_ : List Nat → List Nat → List Nat
[] ++ⁿ ys = ys
(x ∷ xs) ++ⁿ ys = x ∷ (xs ++ⁿ ys)

longest-key : Documented.lengths 0 (4096 ∷ []) ≡ admitted
longest-key = refl

key-past-limit : Documented.lengths 0 (4097 ∷ []) ≡ refused key-too-long
key-past-limit = refl

full-total : Documented.lengths 0 (replicate-n 256 4096) ≡ admitted
full-total = refl

past-total : Documented.lengths 0 (replicate-n 256 4096 ++ⁿ (1 ∷ [])) ≡
  refused too-many-key-bytes
past-total = refl

------------------------------------------------------------------------
-- The placement-probe budget

-- `layout` keeps one counter, [probes], for the whole build. `fits` checks
-- `!probes = 0` and raises Search_exhausted before each slot test, then
-- decrements it. Every seed and every displacement share the counter. The
-- model writes the search once, as a program of slot tests, and gives it
-- two meanings: `run`, which threads the counter as `layout` does, and
-- `cost`, which counts the tests with no limit. Slot-test outcomes are
-- taken as given; the hash functions and the slot state are not modelled.
module Probes where

  data Probe (A : Set) : Set where
    done : A → Nat → Probe A
    exhausted : Probe A

  data Prog : Set → Set₁ where
    ret : ∀ {A} → A → Prog A
    -- One slot test, charged before it is made.
    probe : ∀ {A} → Prog A → Prog A
    bind : ∀ {A B} → Prog B → (B → Prog A) → Prog A

  mutual
    run : ∀ {A} → Prog A → Nat → Probe A
    run (ret a) p = done a p
    run (probe m) zero = exhausted
    run (probe m) (suc p) = run m p
    run (bind m k) p = continue (run m p) k

    continue : ∀ {A B} → Probe B → (B → Prog A) → Probe A
    continue (done b q) k = run (k b) q
    continue exhausted k = exhausted

  value : ∀ {A} → Prog A → A
  value (ret a) = a
  value (probe m) = value m
  value (bind m k) = value (k (value m))

  cost : ∀ {A} → Prog A → Nat
  cost (ret a) = zero
  cost (probe m) = suc (cost m)
  cost (bind m k) = cost m + cost (k (value m))

  -- The answer of a budget of p for a search that needs c tests.
  charge : ∀ {A} → Nat → Nat → A → Probe A
  charge c p a = if p <ᵇ c then exhausted else done a (p ∸ c)

  continue-charge : ∀ {A B} c₁ c₂ p (b : B) (a : A) (k : B → Prog A) →
    (∀ q → run (k b) q ≡ charge c₂ q a) →
    continue (charge c₁ p b) k ≡ charge (c₁ + c₂) p a
  continue-charge zero c₂ p b a k rest = rest p
  continue-charge (suc c₁) c₂ zero b a k rest = refl
  continue-charge (suc c₁) c₂ (suc p) b a k rest =
    continue-charge c₁ c₂ p b a k rest

  -- The budget is exact: with p probes the search returns the unbounded
  -- result and p - c probes left when it needs c ≤ p tests, and stops with
  -- Search_exhausted exactly when it needs more.
  run-exact : ∀ {A} (m : Prog A) p → run m p ≡ charge (cost m) p (value m)
  run-exact (ret a) p = refl
  run-exact (probe m) zero = refl
  run-exact (probe m) (suc p) = run-exact m p
  run-exact (bind m k) p =
    trans (cong (λ r → continue r k) (run-exact m p))
      (continue-charge (cost m) (cost (k (value m))) p (value m)
        (value (k (value m))) k (run-exact (k (value m))))

  within-budget : ∀ {A} (m : Prog A) p → (p <ᵇ cost m) ≡ false →
    run m p ≡ done (value m) (p ∸ cost m)
  within-budget m p fits = trans (run-exact m p) (if-false fits)

  past-budget : ∀ {A} (m : Prog A) p → (p <ᵇ cost m) ≡ true →
    run m p ≡ exhausted
  past-budget m p over = trans (run-exact m p) (if-true over)

  -- `fits` for one displacement: one test per key of the bucket, in link
  -- order, stopping at the first slot that is taken or proposed. A test
  -- outcome `true` means the slot is free.
  try-displacement : List Bool → Prog Bool
  try-displacement [] = ret true
  try-displacement (true ∷ rest) = probe (try-displacement rest)
  try-displacement (false ∷ rest) = probe (ret false)

  -- `seek` tries displacements 0, 1, … in order up to displacement_limit;
  -- running out raises Retry, here [nothing].
  mutual
    seek-displacement : Nat → List (List Bool) → Prog (Maybe Nat)
    seek-displacement d [] = ret nothing
    seek-displacement d (tests ∷ later) =
      bind (try-displacement tests) (found d later)

    found : Nat → List (List Bool) → Bool → Prog (Maybe Nat)
    found d later true = ret (just d)
    found d later false = seek-displacement (suc d) later

  -- A bucket of one key takes the next empty slot without a slot test.
  data Bucket : Set where
    single : Bucket
    group : List (List Bool) → Bucket

  -- `place`: the buckets in order; a Retry abandons the seed.
  mutual
    place : List Bucket → Prog Bool
    place [] = ret true
    place (single ∷ buckets) = place buckets
    place (group attempts ∷ buckets) =
      bind (seek-displacement 0 attempts) (after-bucket buckets)

    after-bucket : List Bucket → Maybe Nat → Prog Bool
    after-bucket buckets (just d) = place buckets
    after-bucket buckets nothing = ret false

  -- `try_seed`: the seeds in order, up to seed_limit; running out is
  -- Search_exhausted, here [false].
  mutual
    try-seeds : List (List Bucket) → Prog Bool
    try-seeds [] = ret false
    try-seeds (buckets ∷ seeds) = bind (place buckets) (after-seed seeds)

    after-seed : List (List Bucket) → Bool → Prog Bool
    after-seed seeds true = ret true
    after-seed seeds false = try-seeds seeds

  -- So a build succeeds exactly when the seeds yield a placement within
  -- the probe budget, and every refusal is Search_exhausted: from the
  -- counter, or from running out of seeds.
  data Outcome : Set where
    placed : Outcome
    search-exhausted : Outcome

  build : Nat → List (List Bucket) → Outcome
  build max-probes seeds = outcome (run (try-seeds seeds) max-probes)
    where
    outcome : Probe Bool → Outcome
    outcome (done true remaining) = placed
    outcome (done false remaining) = search-exhausted
    outcome exhausted = search-exhausted

  build-placed : ∀ max-probes seeds →
    (max-probes <ᵇ cost (try-seeds seeds)) ≡ false →
    value (try-seeds seeds) ≡ true → build max-probes seeds ≡ placed
  build-placed max-probes seeds fits found
    rewrite within-budget (try-seeds seeds) max-probes fits | found = refl

  build-over-budget : ∀ max-probes seeds →
    (max-probes <ᵇ cost (try-seeds seeds)) ≡ true →
    build max-probes seeds ≡ search-exhausted
  build-over-budget max-probes seeds over
    rewrite past-budget (try-seeds seeds) max-probes over = refl

  -- Buckets of one key need no slot test, so a budget of zero places them,
  -- as the native case with max_probes 0 checks.
  singles : Nat → List Bucket
  singles zero = []
  singles (suc n) = single ∷ singles n

  singles-free : ∀ n → cost (place (singles n)) ≡ zero
  singles-free zero = refl
  singles-free (suc n) = singles-free n

  singles-fit : ∀ n → value (place (singles n)) ≡ true
  singles-fit zero = refl
  singles-fit (suc n) = singles-fit n

  singles-placed : ∀ n → build 0 (singles n ∷ []) ≡ placed
  singles-placed n = build-placed 0 (singles n ∷ [])
    (cong (λ c → 0 <ᵇ c)
      (trans (cong (λ c → c + cost (after-seed [] (value (place (singles n)))))
                (singles-free n))
        (cong (λ v → cost (after-seed [] v)) (singles-fit n))))
    (cong (λ v → value (after-seed [] v)) (singles-fit n))
