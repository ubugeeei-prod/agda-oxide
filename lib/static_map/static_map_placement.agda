{-# OPTIONS --safe --without-K #-}

module static_map_placement where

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
