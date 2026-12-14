{-# OPTIONS --safe --without-K #-}

-- Dynamic dependency tracking, after alien-signals.
--
-- A computed node of `signals.graph` names its dependencies once. Here a
-- computed node is a `Reader`: a program that reads earlier nodes one at a
-- time, so which node it reads next may depend on the values it has read,
-- as in `if flag then a else b`. Evaluating a reader records the nodes it
-- read. The store keeps, for every computed node, the reads of its last
-- evaluation, and a sweep reruns a node only when one of those nodes
-- changed.
--
-- Proved here: a reader's value and reads depend only on the nodes it read
-- (`determined`); after a sweep every node holds the value of evaluation
-- from scratch, its recorded reads are those of an evaluation at the new
-- values, and the change mask is exact (`sweep`); a node none of whose
-- last reads changed does not rerun and keeps its value (`not-rerun`), so
-- a batch that writes only cells it did not read never reruns it
-- (`other-cells-quiet`).
module signals.dynamic where

open import prelude.bool using (Bool; true; false; _∧_; _∨_; ∨-false-left; ∨-false-right)
open import prelude.decidable using (DecEq)
open import prelude.equality using (_≡_; refl; sym; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_)
open import prelude.logic using (⊤; tt; _×_; _,_; fst; snd; ⊥-elim)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.nat using (ℕ)
open import signals.graph using
  ( Ctx; _∋_; here; there; Env; lookup; Mask; bit; mark; mark-here; mark-keeps
  ; none; Flag; same; differs
  ; flag-differs; Changes; unchanged-node; changed-node; length; positions
  )

------------------------------------------------------------------------
-- Readers

-- Two stores agree on the nodes a mask marks, as one small type.
Same : ∀ {Γ} → Mask Γ → Env Γ → Env Γ → Set
Same {[]} _ _ _ = ⊤
Same {_ ∷ Γ} (b , m) (x , xs) (y , ys) = (b ≡ true → y ≡ x) × Same m xs ys

-- A getter that depends only on the nodes a mask marks.
Local : ∀ {Γ B} → Mask Γ → (Env Γ → B) → Set
Local {Γ} m g = ∀ {old new : Env Γ} → Same m old new → g new ≡ g old

-- A computation that reads earlier nodes one at a time. `consult` reads
-- through a getter that depends only on the nodes its mask marks, such as
-- a reference to a cell.
data Reader (Γ : Ctx) (A : Set) : Set₁ where
  give : A → Reader Γ A
  read : ∀ {B} → Γ ∋ B → (B → Reader Γ A) → Reader Γ A
  consult : ∀ {B} (m : Mask Γ) (g : Env Γ → B) → Local m g → (B → Reader Γ A) →
    Reader Γ A

-- The union of two masks.
join : ∀ {Γ} → Mask Γ → Mask Γ → Mask Γ
join {[]} _ _ = tt
join {_ ∷ Γ} (a , m) (b , n) = (a ∨ b) , join m n

joined : ∀ {Γ} {A : Set} → Mask Γ → A × Mask Γ → A × Mask Γ
joined m wm = fst wm , join m (snd wm)

marked : ∀ {Γ} {A B : Set} → Γ ∋ B → A × Mask Γ → A × Mask Γ
marked x wm = fst wm , mark x (snd wm)

-- The value of a reader and the nodes it read, in one evaluation.
run : ∀ {Γ A} → Reader Γ A → Env Γ → A × Mask Γ
run (give a) _ = a , none
run (read x k) vs = marked x (run (k (lookup vs x)) vs)
run (consult m g _ k) vs = joined m (run (k (g vs)) vs)

value : ∀ {Γ A} → Reader Γ A → Env Γ → A
value r vs = fst (run r vs)

reads : ∀ {Γ A} → Reader Γ A → Env Γ → Mask Γ
reads r vs = snd (run r vs)

-- Two stores agree on the nodes a mask marks.
Agree : ∀ {Γ} → Mask Γ → Env Γ → Env Γ → Set₁
Agree {Γ} m old new = ∀ {A} (x : Γ ∋ A) → bit m x ≡ true → lookup new x ≡ lookup old x

join-left : ∀ {Γ A} (m n : Mask Γ) (x : Γ ∋ A) → bit m x ≡ true → bit (join m n) x ≡ true
join-left (true , m) (b , n) here _ = refl
join-left (_ , m) (_ , n) (there x) e = join-left m n x e

join-right : ∀ {Γ A} (m n : Mask Γ) (x : Γ ∋ A) → bit n x ≡ true → bit (join m n) x ≡ true
join-right (true , m) (_ , n) here _ = refl
join-right (false , m) (_ , n) here e = e
join-right (_ , m) (_ , n) (there x) e = join-right m n x e

agree-same : ∀ {Γ} (m : Mask Γ) {old new : Env Γ} → Agree m old new → Same m old new
agree-same {[]} _ _ = tt
agree-same {_ ∷ Γ} (b , m) {_ , _} {_ , _} ag =
  (λ e → ag here e) , agree-same m (λ y e → ag (there y) e)

-- A reader depends only on the nodes it read: a store that agrees on them
-- gives the same value and the same reads.
determined : ∀ {Γ A} (r : Reader Γ A) {old new : Env Γ} →
  Agree (reads r old) old new → run r new ≡ run r old
determined (give a) ag = refl
determined (read {B} x k) {old} {new} ag =
  continue (lookup new x) (ag x (mark-here x (reads (k (lookup old x)) old)))
  where
  continue : (v : B) → v ≡ lookup old x →
    marked x (run (k v) new) ≡ marked x (run (k (lookup old x)) old)
  continue _ refl =
    cong (marked x)
      (determined (k (lookup old x))
        (λ y b → ag y (mark-keeps x y (reads (k (lookup old x)) old) b)))
determined (consult {B} m g local k) {old} {new} ag =
  continue (g new) (local (agree-same m (λ y b → ag y (join-left m _ y b))))
  where
  continue : (v : B) → v ≡ g old →
    joined m (run (k v) new) ≡ joined m (run (k (g old)) old)
  continue _ refl =
    cong (joined m)
      (determined (k (g old)) (λ y b → ag y (join-right m (reads (k (g old)) old) y b)))

-- Readers compose.
infixl 1 _>>=ʳ_

_>>=ʳ_ : ∀ {Γ A B} → Reader Γ A → (A → Reader Γ B) → Reader Γ B
give a >>=ʳ k = k a
read x c >>=ʳ k = read x (λ b → c b >>=ʳ k)
consult m g l c >>=ʳ k = consult m g l (λ b → c b >>=ʳ k)

value-bind : ∀ {Γ A B} (r : Reader Γ A) (k : A → Reader Γ B) (vs : Env Γ) →
  value (r >>=ʳ k) vs ≡ value (k (value r vs)) vs
value-bind (give a) k vs = refl
value-bind (read x c) k vs = value-bind (c (lookup vs x)) k vs
value-bind (consult m g l c) k vs = value-bind (c (g vs)) k vs

------------------------------------------------------------------------
-- Graphs

data Graph : Ctx → Set₁ where
  ∅ : Graph []
  signal : ∀ {Γ A} → Graph Γ → DecEq A → Graph (A ∷ Γ)
  computed : ∀ {Γ A} → Graph Γ → DecEq A → Reader Γ A → Graph (A ∷ Γ)

Sources : ∀ {Γ} → Graph Γ → Set
Sources ∅ = ⊤
Sources (signal {A = A} G _) = A × Sources G
Sources (computed G _ _) = Sources G

eval : ∀ {Γ} (G : Graph Γ) → Sources G → Env Γ
eval ∅ _ = tt
eval (signal G _) (v , s) = v , eval G s
eval (computed G _ r) s = value r (eval G s) , eval G s

Patch : ∀ {Γ} → Graph Γ → Set
Patch ∅ = ⊤
Patch (signal {A = A} G _) = Maybe A × Patch G
Patch (computed G _ _) = Patch G

apply : ∀ {Γ} (G : Graph Γ) → Patch G → Sources G → Sources G
apply ∅ _ _ = tt
apply (signal G _) (nothing , p) (v , s) = v , apply G p s
apply (signal G _) (just w , p) (_ , s) = w , apply G p s
apply (computed G _ _) p s = apply G p s

-- For every node, the nodes below it that it read last. A source reads
-- nothing.
Reads : Ctx → Set
Reads [] = ⊤
Reads (_ ∷ Γ) = Mask Γ × Reads Γ

-- The reads of an evaluation from scratch.
track : ∀ {Γ} (G : Graph Γ) → Sources G → Reads Γ
track ∅ _ = tt
track (signal G _) (_ , s) = none , track G s
track (computed G _ r) s = reads r (eval G s) , track G s

------------------------------------------------------------------------
-- The sweep

record Step (Γ : Ctx) : Set where
  constructor step
  field
    values : Env Γ
    changed : Mask Γ
    deps : Reads Γ
    -- The positions of the recomputed nodes, most recent first.
    log : List ℕ

open Step public using (values; changed; deps; log)

-- Whether two masks share a node.
meets : ∀ {Γ} → Mask Γ → Mask Γ → Bool
meets {[]} _ _ = false
meets {_ ∷ Γ} (a , m) (b , n) = (a ∧ b) ∨ meets m n

keep : ∀ {Γ A} → A → Mask Γ → Step Γ → Step (A ∷ Γ)
keep v d (step vs ch ds l) = step (v , vs) (false , ch) (d , ds) l

assign : ∀ {Γ A} → DecEq A → A → A → Step Γ → Step (A ∷ Γ)
assign e v w (step vs ch ds l) = step (w , vs) (differs (e v w) , ch) (none , ds) l

-- A rerun evaluates the reader once and records what it read.
settle : ∀ {Γ A} → DecEq A → A → A × Mask Γ → Step Γ → Step (A ∷ Γ)
settle {Γ} e v wm (step vs ch ds l) =
  step (fst wm , vs) (differs (e v (fst wm)) , ch) (snd wm , ds) (length Γ ∷ l)

rerun : ∀ {Γ A} → Bool → DecEq A → Reader Γ A → A → Mask Γ → Step Γ →
  Step (A ∷ Γ)
rerun false e r v d st = keep v d st
rerun true e r v d st = settle e v (run r (values st)) st

-- A computed node reruns when a node of its last reads changed.
visit : ∀ {Γ A} → DecEq A → Reader Γ A → A → Mask Γ → Step Γ → Step (A ∷ Γ)
visit e r v d st = rerun (meets (changed st) d) e r v d st

propagate : ∀ {Γ} (G : Graph Γ) → Patch G → Env Γ → Reads Γ → Step Γ
propagate ∅ _ _ _ = step tt tt tt []
propagate (signal G e) (nothing , p) (v , vs) (d , ds) = keep v d (propagate G p vs ds)
propagate (signal G e) (just w , p) (v , vs) (_ , ds) = assign e v w (propagate G p vs ds)
propagate (computed G e r) p (v , vs) (d , ds) = visit e r v d (propagate G p vs ds)

------------------------------------------------------------------------
-- The sweep agrees with evaluation from scratch

∧-true : ∀ a → (a ∧ true) ≡ a
∧-true true = refl
∧-true false = refl

-- A mask that meets no node of `n` is clear on every node of `n`.
meets-false : ∀ {Γ A} (m n : Mask Γ) (x : Γ ∋ A) → meets m n ≡ false →
  bit n x ≡ true → bit m x ≡ false
meets-false (a , m) (b , n) here q b≡ =
  trans (sym (∧-true a)) (trans (cong (a ∧_) (sym b≡)) (∨-false-left (a ∧ b) q))
meets-false (a , m) (b , n) (there x) q b≡ =
  meets-false m n x (∨-false-right (a ∧ b) q) b≡

meets-clear : ∀ {Γ} (m n : Mask Γ) →
  (∀ {A} (x : Γ ∋ A) → bit n x ≡ true → bit m x ≡ false) → meets m n ≡ false
meets-clear {[]} _ _ _ = refl
meets-clear {_ ∷ Γ} (a , m) (b , n) clear =
  or-false (head a b (clear here)) (meets-clear m n (λ x → clear (there x)))
  where
  or-false : ∀ {x y} → x ≡ false → y ≡ false → (x ∨ y) ≡ false
  or-false {false} refl refl = refl
  head : ∀ a b → (b ≡ true → a ≡ false) → (a ∧ b) ≡ false
  head false _ _ = refl
  head true true no = no refl
  head true false _ = refl

record Agrees {Γ} (G : Graph Γ) (s : Sources G) (p : Patch G) (r : Step Γ) : Set where
  constructor agrees
  field
    -- Every node holds the value evaluation from scratch gives it.
    consistent : values r ≡ eval G (apply G p s)
    -- Every computed node records the reads of an evaluation at the new
    -- values: the reads of its last evaluation.
    tracked : deps r ≡ track G (apply G p s)
    -- The change mask is exact.
    exact : Changes (changed r) (eval G s) (values r)

-- One computed node, given that the nodes below it are already swept.
visit-agrees : ∀ {Γ A} (e : DecEq A) (r : Reader Γ A) {O N : Env Γ} (b : Bool)
  (st : Step Γ) → meets (changed st) (reads r O) ≡ b → values st ≡ N →
  Changes (changed st) O (values st) →
  (values (rerun b e r (value r O) (reads r O) st) ≡ (value r N , N)) ×
  (deps (rerun b e r (value r O) (reads r O) st) ≡ (reads r N , deps st)) ×
  Changes (changed (rerun b e r (value r O) (reads r O) st)) (value r O , O)
    (values (rerun b e r (value r O) (reads r O) st))
visit-agrees e r {O} {N} false (step vs ch ds l) m refl c =
  cong (_, N) (sym (cong fst same-run)) , cong (_, ds) (sym (cong snd same-run)) ,
    same , c
  where
  same-run : run r N ≡ run r O
  same-run = determined r (λ x b → unchanged-node x c (meets-false ch (reads r O) x m b))
visit-agrees e r {O} {N} true (step vs ch ds l) _ refl c =
  refl , refl , flag-differs (e (value r O) (value r N)) , c

-- Glitch freedom with dynamic dependencies: after a batch every node holds
-- the value evaluation from scratch gives it on the new sources, its reads
-- are those of that evaluation, and the change mask is exact.
sweep : ∀ {Γ} (G : Graph Γ) (s : Sources G) (p : Patch G) →
  Agrees G s p (propagate G p (eval G s) (track G s))
sweep ∅ _ _ = agrees refl refl tt
sweep (signal G e) (v , s) (nothing , p) = kept (propagate G p (eval G s) (track G s)) (sweep G s p)
  where
  kept : ∀ st → Agrees G s p st → Agrees (signal G e) (v , s) (nothing , p) (keep v none st)
  kept (step _ _ _ _) (agrees ok tr c) = agrees (cong (v ,_) ok) (cong (none ,_) tr) (same , c)
sweep (signal G e) (v , s) (just w , p) = put (propagate G p (eval G s) (track G s)) (sweep G s p)
  where
  put : ∀ st → Agrees G s p st → Agrees (signal G e) (v , s) (just w , p) (assign e v w st)
  put (step _ _ _ _) (agrees ok tr c) =
    agrees (cong (w ,_) ok) (cong (none ,_) tr) (flag-differs (e v w) , c)
sweep (computed G e r) s p = finish (sweep G s p)
  where
  st = propagate G p (eval G s) (track G s)
  finish : Agrees G s p st →
    Agrees (computed G e r) s p (visit e r (value r (eval G s)) (reads r (eval G s)) st)
  finish (agrees ok tr c)
    with visit-agrees e r (meets (changed st) (reads r (eval G s))) st refl ok c
  ... | vals , ds , c′ = agrees vals (trans ds (cong (reads r (eval G (apply G p s)) ,_) tr)) c′

------------------------------------------------------------------------
-- Laziness of reruns

-- A computed node none of whose last reads changes in a batch does not
-- rerun: the sweep logs nothing for it, and it keeps its value.
not-rerun : ∀ {Γ A} (G : Graph Γ) (e : DecEq A) (r : Reader Γ A) (s : Sources G)
  (p : Patch G) → Agree (reads r (eval G s)) (eval G s) (eval G (apply G p s)) →
  (log (propagate (computed G e r) p (eval (computed G e r) s) (track (computed G e r) s)) ≡
    log (propagate G p (eval G s) (track G s))) ×
  (fst (values (propagate (computed G e r) p (eval (computed G e r) s)
    (track (computed G e r) s))) ≡ value r (eval G s))
not-rerun G e r s p ag with sweep G s p
... | agrees ok _ c =
  quiet (propagate G p (eval G s) (track G s)) ok c
    (meets-clear _ (reads r (eval G s)) clear)
  where
  st = propagate G p (eval G s) (track G s)
  -- A read node whose bit were set would have changed.
  clear : ∀ {B} (x : _ ∋ B) → bit (reads r (eval G s)) x ≡ true → bit (changed st) x ≡ false
  clear x b = decide (bit (changed st) x) refl
    where
    decide : ∀ β → bit (changed st) x ≡ β → bit (changed st) x ≡ false
    decide false q = q
    decide true q =
      ⊥-elim (changed-node x c q (sym (trans (cong (λ vs → lookup vs x) ok) (ag x b))))
  quiet : ∀ (t : Step _) → values t ≡ eval G (apply G p s) →
    Changes (changed t) (eval G s) (values t) → meets (changed t) (reads r (eval G s)) ≡ false →
    (log (visit e r (value r (eval G s)) (reads r (eval G s)) t) ≡ log t) ×
    (fst (values (visit e r (value r (eval G s)) (reads r (eval G s)) t)) ≡ value r (eval G s))
  quiet (step vs ch ds l) _ _ m = settled (meets ch (reads r (eval G s))) m
    where
    settled : ∀ β → β ≡ false →
      (log (rerun β e r (value r (eval G s)) (reads r (eval G s)) (step vs ch ds l)) ≡ l) ×
      (fst (values (rerun β e r (value r (eval G s)) (reads r (eval G s)) (step vs ch ds l))) ≡
        value r (eval G s))
    settled false refl = refl , refl

-- The nodes a mask marks are cells that a batch does not write.
Unwritten : ∀ {Γ} (G : Graph Γ) → Patch G → Mask Γ → Set
Unwritten ∅ _ _ = ⊤
Unwritten (signal G _) (nothing , p) (_ , m) = Unwritten G p m
Unwritten (signal G _) (just _ , p) (b , m) = (b ≡ false) × Unwritten G p m
Unwritten (computed G _ _) p (b , m) = (b ≡ false) × Unwritten G p m

clear-bit : ∀ {b} → b ≡ true → b ≡ false → ∀ {X : Set} → X
clear-bit refl ()

unwritten-agree : ∀ {Γ} (G : Graph Γ) (p : Patch G) (m : Mask Γ) (s : Sources G) →
  Unwritten G p m → Agree m (eval G s) (eval G (apply G p s))
unwritten-agree ∅ _ _ _ _ () _
unwritten-agree (signal G _) (nothing , p) (_ , m) (v , s) u here _ = refl
unwritten-agree (signal G _) (nothing , p) (_ , m) (v , s) u (there x) b =
  unwritten-agree G p m s u x b
unwritten-agree (signal G _) (just _ , p) (_ , m) (v , s) (clear , u) here b =
  clear-bit b clear
unwritten-agree (signal G _) (just _ , p) (_ , m) (v , s) (_ , u) (there x) b =
  unwritten-agree G p m s u x b
unwritten-agree (computed G _ _) p (_ , m) s (clear , u) here b =
  clear-bit b clear
unwritten-agree (computed G _ _) p (_ , m) s (_ , u) (there x) b =
  unwritten-agree G p m s u x b

-- A batch that writes only cells the node did not read in its last
-- evaluation never reruns it.
other-cells-quiet : ∀ {Γ A} (G : Graph Γ) (e : DecEq A) (r : Reader Γ A) (s : Sources G)
  (p : Patch G) → Unwritten G p (reads r (eval G s)) →
  (log (propagate (computed G e r) p (eval (computed G e r) s) (track (computed G e r) s)) ≡
    log (propagate G p (eval G s) (track G s))) ×
  (fst (values (propagate (computed G e r) p (eval (computed G e r) s)
    (track (computed G e r) s))) ≡ value r (eval G s))
other-cells-quiet G e r s p u =
  not-rerun G e r s p (unwritten-agree G p (reads r (eval G s)) s u)

------------------------------------------------------------------------
-- Exactly the nodes whose reads changed rerun

-- The computed nodes that a change mask demands: those whose recorded
-- reads meet the nodes that changed below them.
demand : ∀ {Γ} → Graph Γ → Mask Γ → Reads Γ → Mask Γ
demand ∅ _ _ = tt
demand (signal G _) (_ , m) (_ , ds) = false , demand G m ds
demand (computed G _ _) (_ , m) (d , ds) = meets m d , demand G m ds

-- The sweep reruns exactly the demanded nodes: its log lists their
-- positions.
log-demand : ∀ {Γ} (G : Graph Γ) (p : Patch G) (vs : Env Γ) (ds : Reads Γ) →
  log (propagate G p vs ds) ≡ positions {Γ} (demand G (changed (propagate G p vs ds)) ds)
log-demand ∅ _ _ _ = refl
log-demand {A ∷ Γ} (signal G e) (nothing , p) (v , vs) (d , ds) =
  kept (propagate G p vs ds) (log-demand G p vs ds)
  where
  kept : ∀ st → log st ≡ positions {Γ} (demand G (changed st) ds) →
    log (keep v d st) ≡ positions {A ∷ Γ} (demand (signal G e) (changed (keep v d st)) (d , ds))
  kept (step _ _ _ _) ok = ok
log-demand {A ∷ Γ} (signal G e) (just w , p) (v , vs) (d , ds) =
  put (propagate G p vs ds) (log-demand G p vs ds)
  where
  put : ∀ st → log st ≡ positions {Γ} (demand G (changed st) ds) →
    log (assign e v w st) ≡ positions {A ∷ Γ} (demand (signal G e) (changed (assign e v w st)) (d , ds))
  put (step _ _ _ _) ok = ok
log-demand {A ∷ Γ} (computed G e r) p (v , vs) (d , ds) =
  visited (propagate G p vs ds) (log-demand G p vs ds)
  where
  visited : ∀ st → log st ≡ positions {Γ} (demand G (changed st) ds) →
    log (visit e r v d st) ≡
      positions {A ∷ Γ} (demand (computed G e r) (changed (visit e r v d st)) (d , ds))
  visited (step vs′ ch ds′ l) ok = decide (meets ch d) refl
    where
    decide : ∀ β → meets ch d ≡ β →
      log (rerun β e r v d (step vs′ ch ds′ l)) ≡
        positions {A ∷ Γ} (demand (computed G e r) (changed (rerun β e r v d (step vs′ ch ds′ l))) (d , ds))
    decide false q = trans ok (cong (λ b → positions {A ∷ Γ} (b , demand G ch ds)) (sym q))
    decide true q =
      trans (cong (length Γ ∷_) ok) (cong (λ b → positions {A ∷ Γ} (b , demand G ch ds)) (sym q))

-- The reads a node recorded, as a mask of the whole context.
reads-of : ∀ {Γ A} → Reads Γ → Γ ∋ A → Mask Γ
reads-of (d , _) here = false , d
reads-of (_ , ds) (there x) = false , reads-of ds x

-- A node none of whose recorded reads changed is not demanded, so it does
-- not rerun.
not-demanded : ∀ {Γ A} (G : Graph Γ) (ch : Mask Γ) (ds : Reads Γ) {old new : Env Γ}
  (x : Γ ∋ A) → Changes ch old new → Agree (reads-of ds x) old new →
  bit (demand G ch ds) x ≡ false
not-demanded ∅ _ _ () _ _
not-demanded (signal G _) (_ , ch) (_ , ds) here _ _ = refl
not-demanded (signal G _) (_ , ch) (_ , ds) {_ , _} {_ , _} (there x) (_ , c) ag =
  not-demanded G ch ds x c (λ y b → ag (there y) b)
not-demanded (computed G _ _) (_ , ch) (d , ds) {_ , old} {_ , new} here (_ , c) ag =
  meets-clear ch d clear
  where
  clear : ∀ {B} (y : _ ∋ B) → bit d y ≡ true → bit ch y ≡ false
  clear y b = decide (bit ch y) refl
    where
    decide : ∀ β → bit ch y ≡ β → bit ch y ≡ false
    decide false q = q
    decide true q = ⊥-elim (changed-node y c q (sym (ag (there y) b)))
not-demanded (computed G _ _) (_ , ch) (_ , ds) {_ , _} {_ , _} (there x) (_ , c) ag =
  not-demanded G ch ds x c (λ y b → ag (there y) b)
