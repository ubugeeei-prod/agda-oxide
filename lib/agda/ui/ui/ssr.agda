{-# OPTIONS --safe --without-K --erasure #-}

-- Server rendering and hydration of `ui.core` components.
--
-- The first render interprets a component with every cell reference
-- standing for its initial value. A ready view renders to a tree, while a
-- view that may wait renders to a status, so the type of `render` itself
-- states that a ready view never waits; `suspense` turns a waiting
-- content into its fallback. On the first load every asynchronous signal
-- is waiting, as the client sees it before any result arrives.
--
-- A server page runs its setup against the backend and renders its client
-- islands with the same first render. Hydration adopts the server's tree
-- when it equals the client's first render. `hydration-correct` shows
-- that hydrating the server's output gives the same tree as mounting on
-- the client, without creating a node.
--
-- A task may fail with a named error. The server streams a page once its
-- host answers tasks: `stream` shows a Suspense boundary's content when
-- its tasks have answered, the fallback while they wait, and the fallback
-- of the nearest error boundary when one failed. `stream-first` shows that
-- the first render is the stream before any task answers, `stream-named`
-- that every failure carries a name the host gave, and `never-fails` that
-- a view whose fault index is `never` never fails, so `catch` never does.
module ui.ssr (Backend : Set) where

open import prelude.bool using (Bool; true; false)
open import prelude.decidable using (yes; no)
open import prelude.either using (left; right)
open import prelude.equality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import prelude.list using (List; []; _∷_; _∈_)
open import prelude.logic using (⊤; tt; _×_; _,_)
open import ui.availability using
  ( ready; mayWait; _⊔_; Faults; never; _∪_; ErrorName; _∈ᶠ_; ∈-left; ∈-right; ∉-never
  ; ∖-keeps; same-name; client
  )
open import ui.html using (tag-name; attr-name; encode)
open import ui.core Backend using
  ( Prog; return; step; new-cell; read-backend; await-task; Signal; observe; constant
  ; map; combine; async; View; text; show; element; void; switch; each; suspense; catch
  ; island; nested; for; Children; Props; attr; []; _∷_; Component; Client; Server; Task
  ; fail-task; fetch-text; call-remote-task; wait; task; attempt-task
  )
open import ui.ssr_render Backend public using
  ( Id; Fault; fault; Status; waiting; value; failed; Avail; status; map-status
  ; bind-status; map-avail; pair-status; both; uncurried; current; text-node
  ; element-node; void-node; attribute; concatenate; second; listed; widen-left
  ; widen-right; props; render; render-setup; children; items; choose; pick; settle; Host
  ; serve; first-render; island-agrees; Mounted; mounted; size; mount; adopt; hydrate
  ; hydration-correct; outcome; stream-props; stream; stream-setup; stream-children
  ; stream-items; stream-choose; stream-pick; stream-settle; recover; stream-page
  ; attempt; run-task; fetching; catch-fallback; suspense-fails; suspense-waits
  )

------------------------------------------------------------------------
-- Named errors

-- Every failure of a status has a name in `E`.
Named : ∀ {A} → List ErrorName → Status A → Set
Named E waiting = ⊤
Named E (value _) = ⊤
Named E (failed e) = Fault.name e ∈ E

named-map : ∀ {A B} E (f : A → B) (s : Status A) → Named E s → Named E (map-status f s)
named-map E f waiting n = n
named-map E f (value _) n = n
named-map E f (failed _) n = n

named-pair : ∀ {A B} E (x : Status A) (y : Status B) → Named E x → Named E y →
  Named E (pair-status x y)
named-pair E (value _) (value _) _ _ = tt
named-pair E (failed _) _ n _ = n
named-pair E (value _) (failed _) _ n = n
named-pair E waiting (failed _) _ n = n
named-pair E waiting waiting _ _ = tt
named-pair E waiting (value _) _ _ = tt
named-pair E (value _) waiting _ _ = tt

-- If the host fails tasks only with errors named in `E`, every failure of
-- the stream is named in `E`: an error boundary sees only the errors of
-- the tasks below it.
module _ (host : Host) (E : List ErrorName)
  (answers : ∀ {@0 φ} {A} (t : Task φ A) → Named E (host t))
  where

  outcome-named : ∀ {p} {@0 ε} {A} (s : Signal Id p ε A) → Named E (outcome host s)
  outcome-named (observe x) = tt
  outcome-named (constant x) = tt
  outcome-named (map f s) = named-map E f (outcome host s) (outcome-named s)
  outcome-named (combine f s t) =
    named-map E (uncurried f) _ (named-pair E (outcome host s) (outcome host t)
      (outcome-named s) (outcome-named t))
  outcome-named (async {φ = φ} s t) = answered (outcome host s) (outcome-named s)
    where
    answered : ∀ x → Named E x → Named E (bind-status x (λ y → host (t y)))
    answered waiting _ = tt
    answered (value y) _ = answers {φ = φ} (t y)
    answered (failed _) n = n

  props-named : ∀ {p} {@0 ε} {t} (ps : Props Id p ε t) → Named E (stream-props host ps)
  props-named [] = tt
  props-named (attr k s ∷ ps) =
    named-map E (attribute (attr-name k)) _
      (named-pair E (map-status (encode k) (outcome host s)) (stream-props host ps)
        (named-map E (encode k) (outcome host s) (outcome-named s)) (props-named ps))

  stream-named : ∀ {p} {@0 ε k} (v : View Id p ε k) → Named E (stream host v)
  setup-named : ∀ {p} {@0 ε k} (c : Client Id (View Id p ε k)) → Named E (stream-setup host c)
  children-named : ∀ {p} {@0 ε k} (cs : Children Id p ε k) →
    Named E (stream-children host cs)
  items-named : ∀ {q} {@0 φ k} {A} (f : A → View Id q φ k) (xs : List A) →
    Named E (stream-items host f xs)
  pick-named : ∀ {q r} {@0 φ ψ k} (a : View Id q φ k) (b : View Id r ψ k) (x : Status Bool) →
    Named E (stream-pick host a b x)

  stream-named (text s) = tt
  stream-named (show s) = named-map E text-node (outcome host s) (outcome-named s)
  stream-named (element t ps _ cs) =
    named-map E (element-node (tag-name t)) _
      (named-pair E (stream-props host ps) (stream-children host cs) (props-named ps)
        (children-named cs))
  stream-named (void t ps _) =
    named-map E (void-node (tag-name t)) (stream-props host ps) (props-named ps)
  stream-named (switch c a b) =
    named-map E second _
      (named-pair E (outcome host c) (stream-pick host a b (outcome host c))
        (outcome-named c) (pick-named a b (outcome host c)))
  stream-named (each s f) =
    named-map E second _
      (named-pair E (outcome host s) (stream-items host f (listed (outcome host s)))
        (outcome-named s) (items-named f (listed (outcome host s))))
  stream-named (for _ _ s f) =
    named-map E second _
      (named-pair E (outcome host s) (stream-items host f (listed (outcome host s)))
        (outcome-named s) (items-named f (listed (outcome host s))))
  stream-named (suspense f c) = settled (stream host c) (stream-named c)
    where
    settled : ∀ x → Named E x → Named E (stream-settle host f x)
    settled waiting _ = stream-named f
    settled (value _) _ = tt
    settled (failed _) n = n
  stream-named (catch f c) = recovered (stream host c)
    where
    recovered : ∀ x → Named E (recover host f x)
    recovered waiting = tt
    recovered (value _) = tt
    recovered (failed _) = stream-named f
  stream-named (island c) = setup-named c
  stream-named (nested c) = setup-named c

  setup-named (return v) = stream-named v
  setup-named (step (new-cell x) k) = setup-named (k x)

  children-named [] = tt
  children-named (v ∷ cs) =
    named-map E concatenate _
      (named-pair E (stream host v) (stream-children host cs) (stream-named v)
        (children-named cs))

  items-named f [] = tt
  items-named f (x ∷ xs) =
    named-map E concatenate _
      (named-pair E (stream host (f x)) (stream-items host f xs) (stream-named (f x))
        (items-named f xs))

  pick-named a b (value true) = stream-named a
  pick-named a b (value false) = stream-named b
  pick-named a b waiting = stream-named a
  pick-named a b (failed _) = stream-named a

------------------------------------------------------------------------
-- The first render is the stream before any task answers

-- A host that has answered nothing yet.
quiet : Host
quiet _ = waiting

-- With nothing answered, nothing fails.
quiet-named : ∀ {@0 φ} {A} (t : Task φ A) → Named [] (quiet t)
quiet-named _ = tt

status-map : ∀ p {A B} (f : A → B) (x : Avail p A) →
  status p (map-avail p f x) ≡ map-status f (status p x)
status-map ready f x = refl
status-map mayWait f x = refl

status-both : ∀ p q {A B} (x : Avail p A) (y : Avail q B) →
  status (p ⊔ q) (both p q x y) ≡ pair-status (status p x) (status q y)
status-both ready q x y = trans (status-map q (x ,_) y) (paired (status q y))
  where
  paired : ∀ s → map-status (x ,_) s ≡ pair-status (value x) s
  paired waiting = refl
  paired (value _) = refl
  paired (failed _) = refl
status-both mayWait q x y = refl

status-map-both : ∀ p q {A B C} (f : A × B → C) (x : Avail p A) (y : Avail q B) →
  status (p ⊔ q) (map-avail (p ⊔ q) f (both p q x y)) ≡
    map-status f (pair-status (status p x) (status q y))
status-map-both p q f x y =
  trans (status-map (p ⊔ q) f (both p q x y)) (cong (map-status f) (status-both p q x y))

status-widen-left : ∀ q r {A} (x : Avail q A) → status (q ⊔ r) (widen-left q r x) ≡ status q x
status-widen-left ready ready x = refl
status-widen-left ready mayWait x = refl
status-widen-left mayWait r s = refl

status-widen-right : ∀ q r {A} (x : Avail r A) → status (q ⊔ r) (widen-right q r x) ≡ status r x
status-widen-right ready r x = refl
status-widen-right mayWait ready x = refl
status-widen-right mayWait mayWait s = refl

first-outcome : ∀ {p} {@0 ε} {A} (s : Signal Id p ε A) → outcome quiet s ≡ status p (current s)
first-outcome (observe x) = refl
first-outcome (constant x) = refl
first-outcome {p} (map f s) =
  trans (cong (map-status f) (first-outcome s)) (sym (status-map p f (current s)))
first-outcome (combine {p} {q} f s t) =
  trans (cong₂ (λ x y → map-status (uncurried f) (pair-status x y)) (first-outcome s)
      (first-outcome t))
    (sym (status-map-both p q (uncurried f) (current s) (current t)))
first-outcome (async s t) =
  answered (outcome quiet s) (outcome-named quiet [] quiet-named s)
  where
  answered : ∀ x → Named [] x → bind-status x (λ y → quiet (t y)) ≡ waiting
  answered waiting _ = refl
  answered (value _) _ = refl
  answered (failed _) ()

first-props : ∀ {p} {@0 ε} {t} (ps : Props Id p ε t) →
  stream-props quiet ps ≡ status p (props ps)
first-props [] = refl
first-props (_∷_ {p} {q} (attr k s) ps) =
  trans
    (cong₂ (λ x y → map-status (attribute (attr-name k)) (pair-status (map-status (encode k) x) y))
      (first-outcome s) (first-props ps))
    (sym (trans (status-map-both p q (attribute (attr-name k)) (map-avail p (encode k) (current s))
        (props ps))
      (cong (λ x → map-status (attribute (attr-name k)) (pair-status x (status q (props ps))))
        (status-map p (encode k) (current s)))))

-- The first render is the stream with nothing answered.
stream-first : ∀ {p} {@0 ε k} (v : View Id p ε k) → stream quiet v ≡ status p (render v)
first-setup : ∀ {p} {@0 ε k} (c : Client Id (View Id p ε k)) →
  stream-setup quiet c ≡ status p (render-setup c)
first-children : ∀ {p} {@0 ε k} (cs : Children Id p ε k) →
  stream-children quiet cs ≡ status p (children cs)
first-items : ∀ {q} {@0 φ k} {A} (f : A → View Id q φ k) (xs : List A) →
  stream-items quiet f xs ≡ status q (items f xs)
first-choose : ∀ {q r} {@0 φ ψ k} (β : Bool) (a : View Id q φ k) (b : View Id r ψ k) →
  stream-choose quiet β a b ≡ status (q ⊔ r) (choose β a b)
first-pick : ∀ {q r} {@0 φ ψ k} (a : View Id q φ k) (b : View Id r ψ k) (x : Status Bool) →
  stream-pick quiet a b x ≡ status (q ⊔ r) (pick a b x)

stream-first (text s) = refl
stream-first {p} (show s) =
  trans (cong (map-status text-node) (first-outcome s)) (sym (status-map p text-node (current s)))
stream-first (element {p} {q} t ps _ cs) =
  trans
    (cong₂ (λ x y → map-status (element-node (tag-name t)) (pair-status x y))
      (first-props ps) (first-children cs))
    (sym (status-map-both p q (element-node (tag-name t)) (props ps) (children cs)))
stream-first {p} (void t ps _) =
  trans (cong (map-status (void-node (tag-name t))) (first-props ps))
    (sym (status-map p (void-node (tag-name t)) (props ps)))
stream-first (switch {p} {q} {r} c a b) =
  trans
    (cong (λ x → map-status second (pair-status x (stream-pick quiet a b x))) (first-outcome c))
    (trans
      (cong (λ y → map-status second (pair-status (status p (current c)) y))
        (first-pick a b (status p (current c))))
      (sym (status-map-both p (q ⊔ r) second (current c) (pick a b (status p (current c))))))
stream-first (each {p} {q} s f) =
  trans
    (cong (λ x → map-status second (pair-status x (stream-items quiet f (listed x))))
      (first-outcome s))
    (trans
      (cong (λ y → map-status second (pair-status (status p (current s)) y))
        (first-items f (listed (status p (current s)))))
      (sym (status-map-both p q second (current s) (items f (listed (status p (current s)))))))
stream-first (for {p} {q} _ _ s f) =
  trans
    (cong (λ x → map-status second (pair-status x (stream-items quiet f (listed x))))
      (first-outcome s))
    (trans
      (cong (λ y → map-status second (pair-status (status p (current s)) y))
        (first-items f (listed (status p (current s)))))
      (sym (status-map-both p q second (current s) (items f (listed (status p (current s)))))))
stream-first (suspense f c) =
  trans (cong (stream-settle quiet f) (stream-first c))
    (settled (render c) (subst (Named []) (stream-first c) (stream-named quiet [] quiet-named c)))
  where
  settled : ∀ x → Named [] x → stream-settle quiet f x ≡ value (settle f x)
  settled waiting _ = stream-first f
  settled (value _) _ = refl
  settled (failed _) ()
stream-first {p} (catch f c) =
  trans (kept (stream quiet c) (stream-named quiet [] quiet-named c)) (stream-first c)
  where
  kept : ∀ x → Named [] x → recover quiet f x ≡ x
  kept waiting _ = refl
  kept (value _) _ = refl
  kept (failed _) ()
stream-first (island c) = first-setup c
stream-first (nested c) = first-setup c

first-setup (return v) = stream-first v
first-setup (step (new-cell x) k) = first-setup (k x)

first-children [] = refl
first-children (_∷_ {p} {q} v cs) =
  trans
    (cong₂ (λ x y → map-status concatenate (pair-status x y)) (stream-first v) (first-children cs))
    (sym (status-map-both p q concatenate (render v) (children cs)))

first-items {ready} f [] = refl
first-items {mayWait} f [] = refl
first-items {ready} f (x ∷ xs) =
  cong₂ (λ a b → map-status concatenate (pair-status a b)) (stream-first (f x)) (first-items f xs)
first-items {mayWait} f (x ∷ xs) =
  cong₂ (λ a b → map-status concatenate (pair-status a b)) (stream-first (f x)) (first-items f xs)

first-choose {q} {r} true a b = trans (stream-first a) (sym (status-widen-left q r (render a)))
first-choose {q} {r} false a b = trans (stream-first b) (sym (status-widen-right q r (render b)))

first-pick a b (value β) = first-choose β a b
first-pick a b waiting = first-choose true a b
first-pick a b (failed _) = first-choose true a b

-- With nothing answered, a streamed page is the served one.
stream-page-first : ∀ {@0 ε k} (db : Backend) (page : Server Id (View Id ready ε k)) →
  stream-page quiet db page ≡ serve db quiet page
stream-page-first db (return v) = stream-first v
stream-page-first db (step (read-backend f) k) = stream-page-first db (k (f db))
stream-page-first db (step (await-task t) k) = refl

------------------------------------------------------------------------
-- A view fails only with the errors its row names

-- Every failure of a status is named in the error row `φ`.
Within : ∀ {A} → Faults → Status A → Set
Within φ waiting = ⊤
Within φ (value _) = ⊤
Within φ (failed e) = Fault.name e ∈ᶠ φ

-- A host is honest when a task fails only with an error its row names.
Honest : Host → Set₁
Honest host = ∀ {φ A} (t : Task φ A) → Within φ (host t)

quiet-honest : Honest quiet
quiet-honest _ = tt

-- `fetching` is honest: each operation that fails needs its error's name
-- in the row. The proof reads the erased row, so it is erased too, as are
-- the proofs below.
@0 run-task-honest : ∀ net {φ A} (t : Prog Id (task φ) A) → Within φ (run-task net t)
run-task-honest net (return x) = tt
run-task-honest net (step (fail-task ⦃ i ⦄ m) k) = i
run-task-honest net {φ} (step (fetch-text ⦃ i ⦄ url) k) with net url
... | waiting = tt
... | value body = run-task-honest net (k body)
... | failed _ = i
run-task-honest net (step (call-remote-task ⦃ i ⦄ f x) k) = i
run-task-honest net (step (wait _) k) = run-task-honest net (k tt)
run-task-honest net {ψ} (step (attempt-task {φ = φ} e inside t) k) =
  through (run-task net t) (run-task-honest net t)
  where
  through : ∀ x → Within φ x → Within ψ (bind-status (attempt e x) (λ r → run-task net (k r)))
  through waiting _ = tt
  through (value a) _ = run-task-honest net (k (right a))
  through (failed f) w with same-name (Fault.name f) e
  ... | yes _ = run-task-honest net (k (left (Fault.message f)))
  ... | no ne = inside (∖-keeps φ ne w)

@0 fetching-honest : ∀ net → Honest (fetching net)
fetching-honest net t = run-task-honest net t

@0 within-map : ∀ {A B} φ (f : A → B) (s : Status A) → Within φ s → Within φ (map-status f s)
within-map φ f waiting w = w
within-map φ f (value _) w = w
within-map φ f (failed _) w = w

@0 within-pair : ∀ {A B} ε φ (x : Status A) (y : Status B) → Within ε x → Within φ y →
  Within (ε ∪ φ) (pair-status x y)
within-pair ε φ (value _) (value _) _ _ = tt
within-pair ε φ (failed _) _ w _ = ∈-left ε φ w
within-pair ε φ (value _) (failed _) _ w = ∈-right ε φ w
within-pair ε φ waiting (failed _) _ w = ∈-right ε φ w
within-pair ε φ waiting waiting _ _ = tt
within-pair ε φ waiting (value _) _ _ = tt
within-pair ε φ (value _) waiting _ _ = tt

@0 within-both : ∀ {A B} φ (x : Status A) (y : Status B) → Within φ x → Within φ y →
  Within φ (pair-status x y)
within-both φ (value _) (value _) _ _ = tt
within-both φ (failed _) _ w _ = w
within-both φ (value _) (failed _) _ w = w
within-both φ waiting (failed _) _ w = w
within-both φ waiting waiting _ _ = tt
within-both φ waiting (value _) _ _ = tt
within-both φ (value _) waiting _ _ = tt

@0 within-left : ∀ {A} ε φ (x : Status A) → Within ε x → Within (ε ∪ φ) x
within-left ε φ waiting w = w
within-left ε φ (value _) w = w
within-left ε φ (failed _) w = ∈-left ε φ w

@0 within-right : ∀ {A} ε φ (x : Status A) → Within φ x → Within (ε ∪ φ) x
within-right ε φ waiting w = w
within-right ε φ (value _) w = w
within-right ε φ (failed _) w = ∈-right ε φ w

module _ (host : Host) (honest : Honest host) where

  @0 outcome-within : ∀ {p ε A} (s : Signal Id p ε A) → Within ε (outcome host s)
  outcome-within (observe x) = tt
  outcome-within (constant x) = tt
  outcome-within {ε = ε} (map f s) = within-map ε f (outcome host s) (outcome-within s)
  outcome-within (combine {ε = ε} {φ = φ} f s t) =
    within-map (ε ∪ φ) (uncurried f) _
      (within-pair ε φ (outcome host s) (outcome host t) (outcome-within s) (outcome-within t))
  outcome-within (async {ε = ε} {φ = φ} s t) = answered (outcome host s) (outcome-within s)
    where
    answered : ∀ x → Within ε x → Within (φ ∪ ε) (bind-status x (λ y → host (t y)))
    answered waiting _ = tt
    answered (value y) _ = within-left φ ε (host (t y)) (honest {φ = φ} (t y))
    answered (failed _) w = ∈-right φ ε w

  @0 props-within : ∀ {p ε t} (ps : Props Id p ε t) → Within ε (stream-props host ps)
  props-within [] = tt
  props-within (_∷_ {ε = ε} {φ = φ} (attr k s) ps) =
    within-map (ε ∪ φ) (attribute (attr-name k)) _
      (within-pair ε φ (map-status (encode k) (outcome host s)) (stream-props host ps)
        (within-map ε (encode k) (outcome host s) (outcome-within s)) (props-within ps))

  -- With an honest host, a view fails only with an error its row names. So
  -- a view whose row is `never` never fails, and a view typed with the
  -- row `only network` fails only with network errors.
  @0 stream-within : ∀ {p ε k} (v : View Id p ε k) → Within ε (stream host v)
  @0 setup-within : ∀ {p ε k} (c : Client Id (View Id p ε k)) → Within ε (stream-setup host c)
  @0 children-within : ∀ {p ε k} (cs : Children Id p ε k) → Within ε (stream-children host cs)
  @0 items-within : ∀ {q φ k A} (f : A → View Id q φ k) (xs : List A) →
    Within φ (stream-items host f xs)

  stream-within (text s) = tt
  stream-within {ε = ε} (show s) = within-map ε text-node (outcome host s) (outcome-within s)
  stream-within (element {ε = ε} {φ = φ} t ps _ cs) =
    within-map (ε ∪ φ) (element-node (tag-name t)) _
      (within-pair ε φ (stream-props host ps) (stream-children host cs) (props-within ps)
        (children-within cs))
  stream-within {ε = ε} (void t ps _) =
    within-map ε (void-node (tag-name t)) (stream-props host ps) (props-within ps)
  stream-within (switch {ε = ε} {φ = φ} {ψ = ψ} c a b) =
    within-map (ε ∪ φ ∪ ψ) second _
      (within-pair ε (φ ∪ ψ) (outcome host c) (stream-pick host a b (outcome host c))
        (outcome-within c) (picked (outcome host c)))
    where
    picked : ∀ x → Within (φ ∪ ψ) (stream-pick host a b x)
    picked (value true) = within-left φ ψ (stream host a) (stream-within a)
    picked (value false) = within-right φ ψ (stream host b) (stream-within b)
    picked waiting = within-left φ ψ (stream host a) (stream-within a)
    picked (failed _) = within-left φ ψ (stream host a) (stream-within a)
  stream-within (each {ε = ε} {φ = φ} s f) =
    within-map (ε ∪ φ) second _
      (within-pair ε φ (outcome host s) (stream-items host f (listed (outcome host s)))
        (outcome-within s) (items-within f (listed (outcome host s))))
  stream-within (for {ε = ε} {φ = φ} _ _ s f) =
    within-map (ε ∪ φ) second _
      (within-pair ε φ (outcome host s) (stream-items host f (listed (outcome host s)))
        (outcome-within s) (items-within f (listed (outcome host s))))
  stream-within (suspense {ε = ε} {φ = φ} f c) = settled (stream host c) (stream-within c)
    where
    settled : ∀ x → Within φ x → Within (ε ∪ φ) (stream-settle host f x)
    settled waiting _ = within-left ε φ (stream host f) (stream-within f)
    settled (value _) _ = tt
    settled (failed _) w = ∈-right ε φ w
  stream-within (catch f c) = recovered (stream host c)
    where
    recovered : ∀ x → Within never (recover host f x)
    recovered waiting = tt
    recovered (value _) = tt
    recovered (failed _) = stream-within f
  stream-within (island c) = setup-within c
  stream-within (nested c) = setup-within c

  setup-within (return v) = stream-within v
  setup-within (step (new-cell x) k) = setup-within (k x)

  children-within [] = tt
  children-within (_∷_ {ε = ε} {φ = φ} v cs) =
    within-map (ε ∪ φ) concatenate _
      (within-pair ε φ (stream host v) (stream-children host cs) (stream-within v)
        (children-within cs))

  items-within f [] = tt
  items-within {φ = φ} f (x ∷ xs) =
    within-map φ concatenate _
      (within-both φ (stream host (f x)) (stream-items host f xs) (stream-within (f x))
        (items-within f xs))

  -- A status within `never` is not a failure.
  @0 within-never : ∀ {A} (x : Status A) → Within never x → Named [] x
  within-never waiting _ = tt
  within-never (value _) _ = tt
  within-never (failed _) w = ∉-never w

  -- A view whose row is `never` never fails ...
  @0 never-fails : ∀ {p k} (v : View Id p never k) → Named [] (stream host v)
  never-fails v = within-never (stream host v) (stream-within v)

  -- ... so neither does an error boundary ...
  @0 catch-never-fails : ∀ {p ε k} (f : View Id ready never k) (c : View Id p ε k) →
    Named [] (stream host (catch f c))
  catch-never-fails f c = never-fails (catch f c)

  -- ... nor a client component that neither waits nor fails.
  @0 client-never-fails : ∀ {k} (c : Component client ready never k) →
    Named [] (stream-setup host c)
  client-never-fails c = within-never (stream-setup host c) (setup-within c)
