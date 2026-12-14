module permission_calculus where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Fractional permissions and the frame rule.
--
-- Each heap cell can be owned in fractions. A permission is counted in
-- quarters: 4 quarters are the full permission, which allows writing; any
-- positive fraction allows reading. A permission heap records, for each
-- location, the fraction a thread holds and the value it expects to see.
-- Two permission heaps are compatible when they agree on shared values and
-- their fractions at each location add up to at most the whole; their
-- join adds the fractions. Proved:
--
-- * the permission algebra: join is commutative and associative, a cell
--   split in two joins back to itself, and the full permission cannot be
--   shared with any other holder;
-- * soundness: a command that runs under its permissions does to the
--   concrete memory what the permission heap predicts;
-- * the frame rule: a command that runs under P also runs under P joined
--   with any compatible frame F, leaves F untouched, and still agrees with
--   the memory;
-- * non-interference: two commands with compatible permissions give the
--   same result in either order.
--
-- The commands are sequential; the last theorem is the reason a parallel
-- composition of such commands would be deterministic, but no parallel
-- semantics is defined here.

infixr 2 _×_
infixr 5 _∷_
infixl 6 _⊕_
infix  4 _≤_
infixr 3 _⨾_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data ⊥ : Set where

absurd : ∀ {A : Set} → ⊥ → A
absurd ()

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y : A} {u v : B} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

------------------------------------------------------------------------
-- Arithmetic on fractions.

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

+-zero : ∀ n → n + zero ≡ n
+-zero zero    = refl
+-zero (suc n) = cong suc (+-zero n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-zero n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero    zero    p = refl
==-sound (suc m) (suc n) p = cong suc (==-sound m n p)
==-sound zero    (suc n) ()
==-sound (suc m) zero    ()

≤-subst : ∀ {a b c} → a ≡ b → a ≤ c → b ≤ c
≤-subst refl p = p

-- The whole permission, in quarters.
full : Nat
full = 4

-- The full permission leaves no room for another holder.
exclusive : ∀ b → full + suc b ≤ full → ⊥
exclusive b (s≤s (s≤s (s≤s (s≤s ()))))

------------------------------------------------------------------------
-- Cells and their algebra.

-- What one holder knows about one location: nothing, or a positive
-- fraction `suc q` quarters together with the value it expects there.
Cell : Set
Cell = Maybe (Nat × Nat)

amount : Nat → Nat
amount q = suc q

-- Compatible cells: wherever both hold a fraction, the values agree and
-- the fractions fit in the whole.
Compat : Cell → Cell → Set
Compat nothing        _              = ⊤
Compat (just _)       nothing        = ⊤
Compat (just (p , v)) (just (q , w)) = (v ≡ w) × (amount p + amount q ≤ full)

-- Joining adds fractions. `suc p + suc q` quarters is stored as `p + suc q`.
join : Cell → Cell → Cell
join nothing        c              = c
join (just c)       nothing        = just c
join (just (p , v)) (just (q , w)) = just (p + suc q , v)

join-nothing : ∀ c → join c nothing ≡ c
join-nothing nothing  = refl
join-nothing (just _) = refl

-- Join is commutative on compatible cells, and associative.
join-comm : ∀ c d → Compat c d → join c d ≡ join d c
join-comm nothing        nothing        _          = refl
join-comm nothing        (just _)       _          = refl
join-comm (just _)       nothing        _          = refl
join-comm (just (p , v)) (just (q , .v)) (refl , _) =
  cong (λ r → just (r , v)) (trans (+-suc p q) (trans (cong suc (+-comm p q)) (sym (+-suc q p))))

join-assoc : ∀ c d e → join (join c d) e ≡ join c (join d e)
join-assoc nothing        d              e              = refl
join-assoc (just c)       nothing        e              = refl
join-assoc (just (p , v)) (just (q , w)) nothing        = refl
join-assoc (just (p , v)) (just (q , w)) (just (r , u)) =
  cong (λ x → just (x , v)) (trans (+-assoc p (suc q) (suc r)) refl)

-- Splitting a fraction of a + b quarters gives a and b, both positive and
-- compatible, and they join back to the original cell.
split : Nat → Nat → Nat → Cell × Cell
split a b v = just (a , v) , just (b , v)

split-join : ∀ a b v → join (fst (split a b v)) (snd (split a b v)) ≡ just (a + suc b , v)
split-join a b v = refl

split-compat : ∀ a b v → amount (a + suc b) ≤ full → Compat (fst (split a b v)) (snd (split a b v))
split-compat a b v fits = refl , fits

-- A writer owns the cell outright: a compatible other holder has nothing.
writer-alone : ∀ v c → Compat (just (3 , v)) c → c ≡ nothing
writer-alone v nothing        _        = refl
writer-alone v (just (q , w)) (_ , fits) = absurd (exclusive q fits)

------------------------------------------------------------------------
-- Heaps of n locations, and the commands.

data Fin : Nat → Set where
  fzero : ∀ {n} → Fin (suc n)
  fsuc  : ∀ {n} → Fin n → Fin (suc n)

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

lookup : ∀ {A n} → Vec A n → Fin n → A
lookup (x ∷ _)  fzero    = x
lookup (_ ∷ xs) (fsuc i) = lookup xs i

update : ∀ {A n} → Vec A n → Fin n → A → Vec A n
update (x ∷ xs) fzero    y = y ∷ xs
update (x ∷ xs) (fsuc i) y = x ∷ update xs i y

-- Concrete memory holds a value at every location; a permission heap holds
-- one cell per location.
Memory PHeap : Nat → Set
Memory n = Vec Nat n
PHeap  n = Vec Cell n

_⊕_ : ∀ {n} → PHeap n → PHeap n → PHeap n
[]       ⊕ []       = []
(c ∷ cs) ⊕ (d ∷ ds) = join c d ∷ (cs ⊕ ds)

Compatible : ∀ {n} → PHeap n → PHeap n → Set
Compatible []       []       = ⊤
Compatible (c ∷ cs) (d ∷ ds) = Compat c d × Compatible cs ds

-- A permission heap agrees with memory when every value it expects is there.
AgreesCell : Cell → Nat → Set
AgreesCell nothing        m = ⊤
AgreesCell (just (_ , v)) m = v ≡ m

Agrees : ∀ {n} → PHeap n → Memory n → Set
Agrees []       []       = ⊤
Agrees (c ∷ cs) (m ∷ ms) = AgreesCell c m × Agrees cs ms

data Cmd (n : Nat) : Set where
  skip  : Cmd n
  store : Fin n → Nat → Cmd n           -- [l] := v
  copy  : Fin n → Fin n → Cmd n         -- [l] := [k]
  _⨾_   : Cmd n → Cmd n → Cmd n

-- The concrete semantics ignores permissions.
run : ∀ {n} → Cmd n → Memory n → Memory n
run skip        m = m
run (store l v) m = update m l v
run (copy l k)  m = update m l (lookup m k)
run (c ⨾ d)     m = run d (run c m)

-- The permission semantics fails unless writes hold the full permission
-- and reads hold some fraction.
writeWith : ∀ {n} → PHeap n → Fin n → Nat → Cell → Maybe (PHeap n)
writeWith P l v nothing        = nothing
writeWith P l v (just (q , _)) with q == 3
... | true  = just (update P l (just (3 , v)))
... | false = nothing

readWith : ∀ {n} → PHeap n → Fin n → Cell → Maybe (PHeap n)
readWith P l nothing        = nothing
readWith P l (just (_ , w)) = writeWith P l w (lookup P l)

_>>=_ : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
just a  >>= f = f a
nothing >>= f = nothing

exec : ∀ {n} → Cmd n → PHeap n → Maybe (PHeap n)
exec skip        P = just P
exec (store l v) P = writeWith P l v (lookup P l)
exec (copy l k)  P = readWith P l (lookup P k)
exec (c ⨾ d)     P = exec c P >>= exec d

------------------------------------------------------------------------
-- Lemmas about heaps.

lookup-⊕ : ∀ {n} (P F : PHeap n) l → lookup (P ⊕ F) l ≡ join (lookup P l) (lookup F l)
lookup-⊕ (c ∷ P) (d ∷ F) fzero    = refl
lookup-⊕ (c ∷ P) (d ∷ F) (fsuc l) = lookup-⊕ P F l

lookup-compat : ∀ {n} (P F : PHeap n) l → Compatible P F → Compat (lookup P l) (lookup F l)
lookup-compat (c ∷ P) (d ∷ F) fzero    (k , _)  = k
lookup-compat (c ∷ P) (d ∷ F) (fsuc l) (_ , ks) = lookup-compat P F l ks

lookup-agrees : ∀ {n} (P : PHeap n) m l → Agrees P m → AgreesCell (lookup P l) (lookup m l)
lookup-agrees (c ∷ P) (x ∷ m) fzero    (a , _)  = a
lookup-agrees (c ∷ P) (x ∷ m) (fsuc l) (_ , as) = lookup-agrees P m l as

-- Updating a location the frame does not hold commutes with the join.
update-⊕ : ∀ {n} (P F : PHeap n) l c → lookup F l ≡ nothing →
           update (P ⊕ F) l c ≡ update P l c ⊕ F
update-⊕ (_ ∷ P) (nothing ∷ F) fzero    c refl = cong (_∷ (P ⊕ F)) (sym (join-nothing c))
update-⊕ (c' ∷ P) (d ∷ F)      (fsuc l) c gap  = cong (join c' d ∷_) (update-⊕ P F l c gap)

update-compat : ∀ {n} (P F : PHeap n) l c → lookup F l ≡ nothing → Compatible P F →
                Compatible (update P l c) F
update-compat (_ ∷ P) (nothing ∷ F) fzero c refl (_ , ks) = compat-nothing c , ks
  where
    compat-nothing : ∀ c → Compat c nothing
    compat-nothing nothing  = tt
    compat-nothing (just _) = tt
update-compat (c' ∷ P) (d ∷ F) (fsuc l) c gap (k , ks) = k , update-compat P F l c gap ks

update-agrees : ∀ {n} (P : PHeap n) m l q v → Agrees P m → Agrees (update P l (just (q , v))) (update m l v)
update-agrees (_ ∷ P) (_ ∷ m) fzero    q v (_ , as) = refl , as
update-agrees (c ∷ P) (x ∷ m) (fsuc l) q v (a , as) = a , update-agrees P m l q v as

-- The memory agrees with a join when it agrees with each part.
agrees-cell-join : ∀ c d x → Compat c d → AgreesCell c x → AgreesCell d x → AgreesCell (join c d) x
agrees-cell-join nothing        d              x _ _ b = b
agrees-cell-join (just _)       nothing        x _ a _ = a
agrees-cell-join (just (p , v)) (just (q , w)) x _ a _ = a

agrees-cell-right : ∀ c d x → Compat c d → AgreesCell (join c d) x → AgreesCell d x
agrees-cell-right nothing        d              x _          a = a
agrees-cell-right (just _)       nothing        x _          a = tt
agrees-cell-right (just (p , v)) (just (q , w)) x (vw , _)   a = trans (sym vw) a

agrees-right : ∀ {n} (P F : PHeap n) m → Compatible P F → Agrees (P ⊕ F) m → Agrees F m
agrees-right []      []      []      _        _        = tt
agrees-right (c ∷ P) (d ∷ F) (x ∷ m) (k , ks) (a , as) = agrees-cell-right c d x k a , agrees-right P F m ks as

------------------------------------------------------------------------
-- Soundness: whatever runs under permissions does to memory what the
-- permission heap predicts.

writeWith-sound : ∀ {n} (P P' : PHeap n) m l v c → lookup P l ≡ c → writeWith P l v c ≡ just P' →
                  Agrees P m → Agrees P' (update m l v)
writeWith-sound P P' m l v nothing        _  () _
writeWith-sound P P' m l v (just (q , _)) _  ok as with q == 3
writeWith-sound P .(update P l (just (3 , v))) m l v (just (q , _)) _ refl as | true =
  update-agrees P m l 3 v as
writeWith-sound P P' m l v (just (q , _)) _ () as | false

subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

cell-value : ∀ {c q w x} → c ≡ just (q , w) → AgreesCell c x → w ≡ x
cell-value refl a = a

sound : ∀ {n} (c : Cmd n) (P P' : PHeap n) m → exec c P ≡ just P' → Agrees P m → Agrees P' (run c m)
sound skip        P .P m refl as = as
sound (store l v) P P' m ok as = writeWith-sound P P' m l v (lookup P l) refl ok as
sound (copy l k)  P P' m ok as with lookup P k in eq
sound (copy l k)  P P' m () as | nothing
sound (copy l k)  P P' m ok as | just (q , w) =
  subst (λ x → Agrees P' (update m l x)) (cell-value eq (lookup-agrees P m k as))
        (writeWith-sound P P' m l w (lookup P l) refl ok as)
sound (c ⨾ d) P P' m ok as with exec c P in ec
sound (c ⨾ d) P P' m () as | nothing
sound (c ⨾ d) P P' m ok as | just Q = sound d Q P' (run c m) ok (sound c P Q m ec as)

------------------------------------------------------------------------
-- The frame rule.

-- A write succeeds under P ⊕ F exactly as under P, and the frame keeps
-- nothing at the written location.
writeWith-frame : ∀ {n} (P P' F : PHeap n) l v → Compatible P F →
  writeWith P l v (lookup P l) ≡ just P' →
  Compatible P' F × writeWith (P ⊕ F) l v (lookup (P ⊕ F) l) ≡ just (P' ⊕ F)
writeWith-frame P P' F l v ks ok with lookup P l in eq
writeWith-frame P P' F l v ks () | nothing
writeWith-frame P P' F l v ks ok | just (q , w) with q == 3 in isFull
writeWith-frame P P' F l v ks () | just (q , w) | false
writeWith-frame P .(update P l (just (3 , v))) F l v ks refl | just (q , w) | true =
  update-compat P F l _ gap ks , written
  where
    q≡3 : q ≡ 3
    q≡3 = ==-sound q 3 isFull
    gap : lookup F l ≡ nothing
    gap = writer-alone w (lookup F l) (at-full q≡3 (subst-compat eq (lookup-compat P F l ks)))
      where
        subst-compat : ∀ {c} → lookup P l ≡ c → Compat (lookup P l) (lookup F l) → Compat c (lookup F l)
        subst-compat refl k = k
        at-full : q ≡ 3 → Compat (just (q , w)) (lookup F l) → Compat (just (3 , w)) (lookup F l)
        at-full refl k = k
    here : lookup (P ⊕ F) l ≡ just (q , w)
    here = trans (lookup-⊕ P F l) (trans (cong (λ c → join c (lookup F l)) eq) (cong (join (just (q , w))) gap))
    written : writeWith (P ⊕ F) l v (lookup (P ⊕ F) l) ≡ just (update P l (just (3 , v)) ⊕ F)
    written rewrite here | isFull = cong just (update-⊕ P F l _ gap)

frame : ∀ {n} (c : Cmd n) (P P' F : PHeap n) → Compatible P F → exec c P ≡ just P' →
        Compatible P' F × exec c (P ⊕ F) ≡ just (P' ⊕ F)
frame skip        P .P F ks refl = ks , refl
frame (store l v) P P' F ks ok = writeWith-frame P P' F l v ks ok
frame (copy l k)  P P' F ks ok with lookup P k in eq
frame (copy l k)  P P' F ks () | nothing
frame (copy l k)  P P' F ks ok | just (q , w) with writeWith-frame P P' F l w ks ok
... | ks' , written =
  ks' , trans (cong (readWith (P ⊕ F) l) (trans (lookup-⊕ P F k) (cong (λ c → join c (lookup F k)) eq)))
              (trans (read-join (lookup F k)) written)
  where
    -- A read sees the same value whatever fraction the frame adds.
    read-join : ∀ d → readWith (P ⊕ F) l (join (just (q , w)) d) ≡ writeWith (P ⊕ F) l w (lookup (P ⊕ F) l)
    read-join nothing  = refl
    read-join (just _) = refl
frame (c ⨾ d) P P' F ks ok with exec c P in ec
frame (c ⨾ d) P P' F ks () | nothing
frame (c ⨾ d) P P' F ks ok | just Q with frame c P Q F ks ec
... | ksQ , ranQ with frame d Q P' F ksQ ok
...   | ks' , ranD rewrite ranQ = ks' , ranD

-- Soundness and the frame rule together: running c on memory that agrees
-- with P ⊕ F keeps F's view of the memory intact.
frame-memory : ∀ {n} (c : Cmd n) (P P' F : PHeap n) m → Compatible P F → exec c P ≡ just P' →
               Agrees (P ⊕ F) m → Agrees F (run c m)
frame-memory c P P' F m ks ok as with frame c P P' F ks ok
... | ks' , ran = agrees-right P' F (run c m) ks' (sound c (P ⊕ F) (P' ⊕ F) m ran as)

------------------------------------------------------------------------
-- Non-interference: commands with compatible permissions commute.

compat-sym : ∀ c d → Compat c d → Compat d c
compat-sym nothing        nothing        _          = tt
compat-sym nothing        (just _)       _          = tt
compat-sym (just _)       nothing        _          = tt
compat-sym (just (p , v)) (just (q , w)) (vw , fits) = sym vw , ≤-subst (+-comm (amount p) (amount q)) fits

compatible-sym : ∀ {n} (P F : PHeap n) → Compatible P F → Compatible F P
compatible-sym []      []      _        = tt
compatible-sym (c ∷ P) (d ∷ F) (k , ks) = compat-sym c d k , compatible-sym P F ks

⊕-comm : ∀ {n} (P F : PHeap n) → Compatible P F → P ⊕ F ≡ F ⊕ P
⊕-comm []      []      _        = refl
⊕-comm (c ∷ P) (d ∷ F) (k , ks) = cong₂ _∷_ (join-comm c d k) (⊕-comm P F ks)

commute : ∀ {n} (c d : Cmd n) (P Q P' Q' : PHeap n) → Compatible P Q →
          exec c P ≡ just P' → exec d Q ≡ just Q' →
          (exec (c ⨾ d) (P ⊕ Q) ≡ just (P' ⊕ Q')) × (exec (d ⨾ c) (P ⊕ Q) ≡ just (P' ⊕ Q'))
commute c d P Q P' Q' ks okc okd with frame c P P' Q ks okc | frame d Q Q' P (compatible-sym P Q ks) okd
... | ksP' , ranc | ksQ' , rand = first , second
  where
    first : exec (c ⨾ d) (P ⊕ Q) ≡ just (P' ⊕ Q')
    first rewrite ranc | ⊕-comm P' Q ksP'
      with frame d Q Q' P' (compatible-sym P' Q ksP') okd
    ... | ks'' , ran' rewrite ran' = cong just (⊕-comm Q' P' ks'')
    second : exec (d ⨾ c) (P ⊕ Q) ≡ just (P' ⊕ Q')
    second rewrite ⊕-comm P Q ks | rand | ⊕-comm Q' P ksQ'
      with frame c P P' Q' (compatible-sym Q' P ksQ') okc
    ... | ks'' , ran' rewrite ran' = refl

------------------------------------------------------------------------
-- Computed examples. Two threads share location 2 for reading, half
-- each (2 quarters, stored as 1); each owns one location outright.

l₀ l₁ l₂ : Fin 3
l₀ = fzero
l₁ = fsuc fzero
l₂ = fsuc (fsuc fzero)

threadA threadB : PHeap 3
threadA = just (3 , 0) ∷ nothing ∷ just (1 , 7) ∷ []
threadB = nothing ∷ just (3 , 0) ∷ just (1 , 7) ∷ []

compatible-AB : Compatible threadA threadB
compatible-AB = tt , tt , (refl , s≤s (s≤s (s≤s (s≤s z≤n)))) , tt

-- Each thread copies the shared value into its own cell.
copies : exec (copy l₀ l₂) threadA ≡ just (just (3 , 7) ∷ nothing ∷ just (1 , 7) ∷ [])
copies = refl

-- With half of location 2, a thread can read it but not write it.
half-cannot-write : exec (store l₂ 9) threadA ≡ nothing
half-cannot-write = refl

-- Joined, the two halves are the full permission, and the write succeeds.
joined-can-write : exec (store l₂ 9) (threadA ⊕ threadB) ≡ just (just (3 , 0) ∷ just (3 , 0) ∷ just (3 , 9) ∷ [])
joined-can-write = refl

-- Both orders of the two threads' copies agree, by `commute`.
both-orders : exec (copy l₀ l₂ ⨾ copy l₁ l₂) (threadA ⊕ threadB)
            ≡ exec (copy l₁ l₂ ⨾ copy l₀ l₂) (threadA ⊕ threadB)
both-orders with commute (copy l₀ l₂) (copy l₁ l₂) threadA threadB _ _ compatible-AB refl refl
... | one , other = trans one (sym other)
