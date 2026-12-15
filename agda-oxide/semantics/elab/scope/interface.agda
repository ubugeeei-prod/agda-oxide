{-# OPTIONS --safe --without-K #-}

module interface where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc; _+_; _-_; _==_) renaming (Nat to ℕ)

infixr 6 _∧_

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ b = false

cong : ∀ {A B : Set} (f : A → B) {a b} → a ≡ b → f a ≡ f b
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {a a′ b b′} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
cong₂ f refl refl = refl

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero zero same = refl
==-sound (suc m) (suc n) same = cong suc (==-sound m n same)

-- A builtin is bound to a definition or to nothing.
same : Maybe ℕ → Maybe ℕ → Bool
same nothing nothing = true
same (just m) (just n) = m == n
same nothing (just _) = false
same (just _) nothing = false

same-sound : ∀ a b → same a b ≡ true → a ≡ b
same-sound nothing nothing agree = refl
same-sound (just m) (just n) agree = cong just (==-sound m n agree)

-- The session answers every lookup of a builtin. The module being checked
-- also has the answers that its own imports give.
Answers : Set
Answers = ℕ → Maybe ℕ

-- What a check saw, and whether every answer was the one its imports give.
data Seen : Set where
  seen : (reusable : Bool) (answers : List (Maybe ℕ)) → Seen

reusable : Seen → Bool
reusable (seen flag _) = flag

answers : Seen → List (Maybe ℕ)
answers (seen _ found) = found

look : Maybe ℕ → Maybe ℕ → Seen → Seen
look session own (seen flag found) = seen (same session own ∧ flag) (session ∷ found)

check : (session view : Answers) → List ℕ → Seen
check session view [] = seen true []
check session view (name ∷ names) = look (session name) (view name) (check session view names)

map : ∀ {A B : Set} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs

∧-left : ∀ a b → a ∧ b ≡ true → a ≡ true
∧-left true b both = refl

∧-right : ∀ a b → a ∧ b ≡ true → b ≡ true
∧-right true b both = both

look-own : ∀ session own before rest →
  (reusable before ≡ true → answers before ≡ rest) →
  reusable (look session own before) ≡ true →
  answers (look session own before) ≡ own ∷ rest
look-own session own (seen flag found) rest earlier both =
  cong₂ _∷_
    (same-sound session own (∧-left (same session own) flag both))
    (earlier (∧-right (same session own) flag both))

-- A check that stayed reusable saw exactly what its own imports answer. What
-- the session held beyond them made no difference to it.
reusable-sees-own : ∀ session view names → reusable (check session view names) ≡ true →
  answers (check session view names) ≡ map view names
reusable-sees-own session view [] flag = refl
reusable-sees-own session view (name ∷ names) flag =
  look-own (session name) (view name) (check session view names) (map view names)
    (reusable-sees-own session view names) flag

-- So two sessions that a reusable check cannot tell apart give it the same
-- answers: the check is a function of its imports.
trans : ∀ {A : Set} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
trans refl same′ = same′

sym : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
sym refl = refl

same-answers : ∀ first second view names →
  reusable (check first view names) ≡ true → reusable (check second view names) ≡ true →
  answers (check first view names) ≡ answers (check second view names)
same-answers first second view names here there =
  trans (reusable-sees-own first view names here)
    (sym (reusable-sees-own second view names there))

-- One lookup that the imports answer otherwise ends reuse for good.
look-stays : ∀ session own before → reusable before ≡ false →
  reusable (look session own before) ≡ false
look-stays session own (seen false found) refl = ∧-false (same session own)
  where
  ∧-false : ∀ a → a ∧ false ≡ false
  ∧-false true = refl
  ∧-false false = refl

-- The steps of a module are those of its whole check without the steps that
-- checking its imports took.
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {m} → zero ≤ m
  s≤s : ∀ {k m} → k ≤ m → suc k ≤ suc m

cost : (steps nested : ℕ) → ℕ
cost steps nested = steps - nested

own-and-nested : ∀ nested steps → nested ≤ steps → nested + cost steps nested ≡ steps
own-and-nested zero steps z≤n = refl
own-and-nested (suc nested) (suc steps) (s≤s within) = cong suc (own-and-nested nested steps within)

------------------------------------------------------------------------
-- Builtin bindings agree within a view and across a session

-- A builtin binding, such as NATURAL or a FROMNAT converter, decides what
-- a literal means. Pinned Agda 2.8.0, checking without interface files,
-- carries the bindings of every module a session has checked into the
-- next module, even one that does not import it. A module that binds
-- NATURAL and a later sibling that imports Agda.Builtin.Nat are refused
-- with DuplicateBuiltinBinding in either order, and a later sibling may
-- write literals that only an earlier one's binding makes legal. So a
-- session binds each builtin at most once, and the kernel may fold
-- literals by the session's view.
--
-- The model numbers builtins and definitions. An interface is the list of
-- events a module's check recorded: a binding, or an imported interface
-- with its own events. `bring` applies events to a view, newest binding
-- first, as `Interface.apply` does. `admit` checks a module's events as
-- `bind_builtin` and the import check do: a binding is refused when the
-- view already binds the builtin, and an import is refused when
-- `conflicts` finds one of its bindings bound otherwise in the view, as
-- `Interface.conflict` does. `admit-all` admits a session's modules in
-- order, each from the view that the earlier ones left. The section
-- proves:
--
-- * `admit-view`: an admitted module's view is its starting view with its
--   own events brought in front.
-- * `admit-agree`: if every imported interface was itself admitted, an
--   admitted view binds each builtin to at most one definition.
-- * `imports-agree`: every builtin that an imported module resolved, the
--   importing module resolves to the same definition.
-- * `session-agree` and `session-resolves`: the view of an admitted
--   session binds each builtin at most once, and answers every module's
--   own bindings and those its imports bring. Folding literals by the
--   session's view therefore never reads a module's literal under a
--   binding other than the one its check resolved.
-- * Evaluated examples: two modules that bind builtin 0 to 1 and to 2 are
--   each admitted alone. Their combined views answer 2 in the module that
--   bound 1, which is why separately admitted views must not be combined.
--   A session admits only the first of the two, in either order, and a
--   module importing both is refused.
--
-- The model omits the `brought` set that skips an interface met twice,
-- the reuse flag that the section above covers, instances, and the
-- kernel's folding of literals. It is a specification of the rule, not a
-- proof about `interface.ml`, `session.ml`, or the kernel.
module LiteralViews where
  data Empty : Set where

  absurd : {A : Set} → Empty → A
  absurd ()

  data Either (A B : Set) : Set where
    left : A → Either A B
    right : B → Either A B

  infixr 5 _++_
  infix 4 _∈_

  data Binding : Set where
    _↦_ : (builtin target : ℕ) → Binding

  data Event : Set where
    bound-to : ℕ → ℕ → Event
    imported : List Event → Event

  View : Set
  View = List Binding

  _++_ : View → View → View
  [] ++ v = v
  (x ∷ u) ++ v = x ∷ (u ++ v)

  bring : View → Event → View
  bring* : View → List Event → View

  bring v (bound-to b t) = (b ↦ t) ∷ v
  bring v (imported es) = bring* v es

  bring* v [] = v
  bring* v (e ∷ es) = bring* (bring v e) es

  data Answer : Set where
    unbound : Answer
    bound : ℕ → Answer

  pick : Bool → ℕ → Answer → Answer
  pick true t _ = bound t
  pick false _ a = a

  lookup : ℕ → View → Answer
  lookup b [] = unbound
  lookup b ((c ↦ t) ∷ v) = pick (b == c) t (lookup b v)

  not : Bool → Bool
  not true = false
  not false = true

  _||_ : Bool → Bool → Bool
  true || _ = true
  false || b = b

  differs : Answer → ℕ → Bool
  differs unbound _ = false
  differs (bound s) t = not (s == t)

  conflicts : View → Event → Bool
  conflicts* : View → List Event → Bool

  conflicts v (bound-to b t) = differs (lookup b v) t
  conflicts v (imported es) = conflicts* v es

  conflicts* v [] = false
  conflicts* v (e ∷ es) = conflicts v e || conflicts* v es

  free : Answer → Bool
  free unbound = true
  free (bound _) = false

  guard : Bool → Maybe View → Maybe View
  guard true r = r
  guard false _ = nothing

  admit : View → List Event → Maybe View
  admit v [] = just v
  admit v (bound-to b t ∷ es) = guard (free (lookup b v)) (admit ((b ↦ t) ∷ v) es)
  admit v (imported is ∷ es) = guard (not (conflicts* v is)) (admit (bring* v is) es)

  -- The two-module example.
  first second both : List Event
  first = bound-to 0 1 ∷ []
  second = bound-to 0 2 ∷ []
  both = imported first ∷ imported second ∷ []

  _ : admit [] first ≡ just (bring* [] first)
  _ = refl

  _ : admit [] second ≡ just (bring* [] second)
  _ = refl

  _ : lookup 0 (bring* [] first) ≡ bound 1
  _ = refl

  -- The session holds both; its view answers the second binding.
  _ : lookup 0 (bring* [] both) ≡ bound 2
  _ = refl

  _ : admit [] both ≡ nothing
  _ = refl

  -- Facts about views.
  data _∈_ {A : Set} (x : A) : List A → Set where
    here : ∀ {xs} → x ∈ (x ∷ xs)
    there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

  -- A view agrees when it binds each builtin to at most one definition.
  Agree : View → Set
  Agree v = ∀ {b b′ t s} → (b ↦ t) ∈ v → (b′ ↦ s) ∈ v → b ≡ b′ → t ≡ s

  ==-refl : ∀ n → (n == n) ≡ true
  ==-refl zero = refl
  ==-refl (suc n) = ==-refl n

  ∈-++ : ∀ {x} u {v} → x ∈ (u ++ v) → Either (x ∈ u) (x ∈ v)
  ∈-++ [] m = right m
  ∈-++ (_ ∷ u) here = left here
  ∈-++ (_ ∷ u) (there m) with ∈-++ u m
  ... | left n = left (there n)
  ... | right n = right n

  ∈-left : ∀ {x} u {v} → x ∈ u → x ∈ (u ++ v)
  ∈-left (_ ∷ u) here = here
  ∈-left (_ ∷ u) (there m) = there (∈-left u m)

  ∈-right : ∀ {x} u {v} → x ∈ v → x ∈ (u ++ v)
  ∈-right [] m = m
  ∈-right (_ ∷ u) m = there (∈-right u m)

  -- Bringing events adds the same bindings in front of any view.
  bring-++ : ∀ u v e → bring (u ++ v) e ≡ bring u e ++ v
  bring*-++ : ∀ u v es → bring* (u ++ v) es ≡ bring* u es ++ v

  bring-++ u v (bound-to b t) = refl
  bring-++ u v (imported es) = bring*-++ u v es

  bring*-++ u v [] = refl
  bring*-++ u v (e ∷ es) =
    trans (cong (λ w → bring* w es) (bring-++ u v e)) (bring*-++ (bring u e) v es)

  brought : View → List Event → View
  brought v es = bring* [] es ++ v

  bring*-front : ∀ v es → bring* v es ≡ brought v es
  bring*-front v es = bring*-++ [] v es

  -- A lookup finds a binding of the view, and in an agreeing view it finds
  -- every binding of its builtin.
  found-head : ∀ {b c t s v} → b ≡ c → bound t ≡ bound s → (b ↦ s) ∈ ((c ↦ t) ∷ v)
  found-head refl refl = here

  step-sound : ∀ e b c t s v → (b == c) ≡ e → pick e t (lookup b v) ≡ bound s →
    (lookup b v ≡ bound s → (b ↦ s) ∈ v) → (b ↦ s) ∈ ((c ↦ t) ∷ v)
  step-sound true b c t s v q r _ = found-head (==-sound b c q) r
  step-sound false b c t s v q r f = there (f r)

  lookup-sound : ∀ b v {s} → lookup b v ≡ bound s → (b ↦ s) ∈ v
  lookup-sound b [] ()
  lookup-sound b ((c ↦ t) ∷ v) {s} p =
    step-sound (b == c) b c t s v refl p (lookup-sound b v)

  clash : ∀ {A : Set} {x : Bool} → x ≡ true → x ≡ false → A
  clash refl ()

  agree-step : ∀ e {b c s t v} → (b == c) ≡ e → Agree ((c ↦ s) ∷ v) →
    (b ↦ t) ∈ ((c ↦ s) ∷ v) → (Agree v → (b ↦ t) ∈ v → lookup b v ≡ bound t) →
    pick e s (lookup b v) ≡ bound t
  agree-step true {b} {c} q ag m _ = cong bound (ag here m (sym (==-sound b c q)))
  agree-step false {b} q ag here _ = clash (==-refl b) q
  agree-step false q ag (there m) f =
    f (λ x y e → ag (there x) (there y) e) m

  lookup-agree : ∀ {v b t} → Agree v → (b ↦ t) ∈ v → lookup b v ≡ bound t
  lookup-agree {(c ↦ s) ∷ v} {b} ag m =
    agree-step (b == c) refl ag m lookup-agree

  -- Facts about the checks.
  guard-just : ∀ c r {w} → guard c r ≡ just w → r ≡ just w
  guard-just true r p = p
  guard-just false r ()

  guard-true : ∀ c r {w} → guard c r ≡ just w → c ≡ true
  guard-true true r _ = refl
  guard-true false r ()

  free-unbound : ∀ a → free a ≡ true → a ≡ unbound
  free-unbound unbound _ = refl
  free-unbound (bound _) ()

  not-true : ∀ c → not c ≡ true → c ≡ false
  not-true false _ = refl
  not-true true ()

  not-false : ∀ c → not c ≡ false → c ≡ true
  not-false true _ = refl
  not-false false ()

  ||-false-left : ∀ a b → (a || b) ≡ false → a ≡ false
  ||-false-left false b _ = refl
  ||-false-left true b ()

  ||-false-right : ∀ a b → (a || b) ≡ false → b ≡ false
  ||-false-right false b p = p
  ||-false-right true b ()

  subst : ∀ {A : Set} (P : A → Set) {x y} → x ≡ y → P x → P y
  subst P refl p = p

  unbound-bound : ∀ {t} → unbound ≡ bound t → Empty
  unbound-bound ()

  -- An admitted module's view is the one its own events bring.
  admit-view : ∀ v es {w} → admit v es ≡ just w → w ≡ bring* v es
  admit-view v [] refl = refl
  admit-view v (bound-to b t ∷ es) p =
    admit-view ((b ↦ t) ∷ v) es (guard-just (free (lookup b v)) _ p)
  admit-view v (imported is ∷ es) p =
    admit-view (bring* v is) es (guard-just (not (conflicts* v is)) _ p)

  -- Admitted views agree.
  agree-[] : Agree []
  agree-[] ()

  extend-agree : ∀ {b t v} → lookup b v ≡ unbound → Agree v → Agree ((b ↦ t) ∷ v)
  extend-agree p ag here here _ = refl
  extend-agree p ag here (there n) refl =
    absurd (unbound-bound (trans (sym p) (lookup-agree ag n)))
  extend-agree p ag (there n) here refl =
    absurd (unbound-bound (trans (sym p) (lookup-agree ag n)))
  extend-agree p ag (there m) (there n) e = ag m n e

  Cross : View → View → Set
  Cross u v = ∀ {b b′ t s} → (b ↦ t) ∈ u → (b′ ↦ s) ∈ v → b ≡ b′ → t ≡ s

  append-agree : ∀ u {v} → Agree u → Agree v → Cross u v → Agree (u ++ v)
  append-agree u au av cr m n e with ∈-++ u m | ∈-++ u n
  ... | left m′ | left n′ = au m′ n′ e
  ... | right m′ | right n′ = av m′ n′ e
  ... | left m′ | right n′ = cr m′ n′ e
  ... | right m′ | left n′ = sym (cr n′ m′ (sym e))

  -- An import without conflicts agrees with the view it joins.
  calm : ∀ {v} e → conflicts v e ≡ false → Agree v → Cross (bring [] e) v
  calm* : ∀ {v} es → conflicts* v es ≡ false → Agree v → Cross (bring* [] es) v

  calm {v} (bound-to b t) p ag here n refl =
    sym (==-sound _ t (not-false _
      (trans (sym (cong (λ a → differs a t) (lookup-agree ag n))) p)))
  calm (bound-to b t) p ag (there ()) n e
  calm (imported es) p ag m n e = calm* es p ag m n e

  calm* [] p ag () n e
  calm* {v} (e ∷ es) p ag m n eq
    with ∈-++ (bring* [] es) (subst (λ w → _ ∈ w) (bring*-front (bring [] e) es) m)
  ... | left m′ = calm* es (||-false-right (conflicts v e) _ p) ag m′ n eq
  ... | right m′ = calm e (||-false-left (conflicts v e) _ p) ag m′ n eq

  -- Every imported interface was itself admitted, so its view agrees.
  data Sound : List Event → Set where
    sound-end : Sound []
    sound-bound : ∀ {b t es} → Sound es → Sound (bound-to b t ∷ es)
    sound-import : ∀ {is es} → Agree (bring* [] is) → Sound es → Sound (imported is ∷ es)

  admit-agree : ∀ v es {w} → Agree v → Sound es → admit v es ≡ just w → Agree w
  admit-agree v [] ag sound-end refl = ag
  admit-agree v (bound-to b t ∷ es) ag (sound-bound s) p =
    admit-agree ((b ↦ t) ∷ v) es
      (extend-agree (free-unbound _ (guard-true (free (lookup b v)) _ p)) ag) s
      (guard-just (free (lookup b v)) _ p)
  admit-agree v (imported is ∷ es) ag (sound-import ai s) p =
    admit-agree (bring* v is) es
      (subst Agree (sym (bring*-front v is))
        (append-agree (bring* [] is) ai ag
          (calm* is (not-true _ (guard-true (not (conflicts* v is)) _ p)) ag)))
      s (guard-just (not (conflicts* v is)) _ p)

  -- An admitted module is a module whose own check agrees.
  admitted-agree : ∀ es {w} → Sound es → admit [] es ≡ just w → Agree (bring* [] es)
  admitted-agree es s p = subst Agree (admit-view [] es p) (admit-agree [] es agree-[] s p)

  -- What an import resolved, the importing module resolves the same way.
  reach : ∀ {x is} v es → imported is ∈ es → x ∈ bring* [] is → x ∈ bring* v es
  reach {x} {is} v (imported is ∷ es) here m =
    subst (λ w → x ∈ w) (sym (bring*-front (bring* v is) es))
      (∈-right (bring* [] es)
        (subst (λ w → x ∈ w) (sym (bring*-front v is)) (∈-left (bring* [] is) m)))
  reach v (e ∷ es) (there i) m = reach (bring v e) es i m

  imports-agree : ∀ es {w is b t} → Sound es → admit [] es ≡ just w →
    imported is ∈ es → lookup b (bring* [] is) ≡ bound t → lookup b w ≡ bound t
  imports-agree es {w} {is} {b} s p i r =
    lookup-agree (admit-agree [] es agree-[] s p)
      (subst (λ u → (b ↦ _) ∈ u) (sym (admit-view [] es p))
        (reach [] es i (lookup-sound b (bring* [] is) r)))

  -- A session checks its modules in order. Agda 2.8.0 without interface
  -- files carries every builtin binding of a checked module into the next,
  -- even one that does not import it, so each module is admitted from the
  -- view that the earlier ones left.
  bind-maybe : Maybe View → (View → Maybe View) → Maybe View
  bind-maybe nothing _ = nothing
  bind-maybe (just w) k = k w

  admit-all : View → List (List Event) → Maybe View
  admit-all v [] = just v
  admit-all v (m ∷ ms) = bind-maybe (admit v m) (λ w → admit-all w ms)

  data AllSound : List (List Event) → Set where
    all-end : AllSound []
    all-cons : ∀ {m ms} → Sound m → AllSound ms → AllSound (m ∷ ms)

  -- The second of two sibling modules that bind builtin 0 is refused, in
  -- either order, as Agda refuses it with DuplicateBuiltinBinding.
  _ : admit-all [] (first ∷ second ∷ []) ≡ nothing
  _ = refl

  _ : admit-all [] (second ∷ first ∷ []) ≡ nothing
  _ = refl

  admit-keeps : ∀ v es {w x} → admit v es ≡ just w → x ∈ v → x ∈ w
  admit-keeps v es {w} {x} p m =
    subst (λ u → x ∈ u) (sym (trans (admit-view v es p) (bring*-front v es)))
      (∈-right (bring* [] es) m)

  admit-own : ∀ v es {w x} → admit v es ≡ just w → x ∈ bring* [] es → x ∈ w
  admit-own v es {w} {x} p m =
    subst (λ u → x ∈ u) (sym (trans (admit-view v es p) (bring*-front v es)))
      (∈-left (bring* [] es) m)

  session-agree : ∀ v ms {V} → Agree v → AllSound ms → admit-all v ms ≡ just V → Agree V
  session-agree v [] ag _ refl = ag
  session-agree v (m ∷ ms) {V} ag (all-cons s ss) p = go (admit v m) refl p
    where
      go : ∀ r → admit v m ≡ r → bind-maybe r (λ w → admit-all w ms) ≡ just V → Agree V
      go nothing _ ()
      go (just w) q p′ = session-agree w ms (admit-agree v m ag s q) ss p′

  session-keeps : ∀ v ms {V x} → admit-all v ms ≡ just V → x ∈ v → x ∈ V
  session-keeps v [] refl m = m
  session-keeps v (e ∷ ms) {V} {x} p m = go (admit v e) refl p
    where
      go : ∀ r → admit v e ≡ r → bind-maybe r (λ w → admit-all w ms) ≡ just V → x ∈ V
      go nothing _ ()
      go (just w) q p′ = session-keeps w ms p′ (admit-keeps v e q m)

  session-own : ∀ v ms {V m x} → admit-all v ms ≡ just V → m ∈ ms →
    x ∈ bring* [] m → x ∈ V
  session-own v (m ∷ ms) {V} {.m} {x} p here n = go (admit v m) refl p
    where
      go : ∀ r → admit v m ≡ r → bind-maybe r (λ w → admit-all w ms) ≡ just V → x ∈ V
      go nothing _ ()
      go (just w) q p′ = session-keeps w ms p′ (admit-own v m q n)
  session-own v (e ∷ ms) {V} {m} {x} p (there i) n = go (admit v e) refl p
    where
      go : ∀ r → admit v e ≡ r → bind-maybe r (λ w → admit-all w ms) ≡ just V → x ∈ V
      go nothing _ ()
      go (just w) q p′ = session-own w ms p′ i n

  -- So the session's view, which the kernel folds literals by, answers
  -- every module's own bindings and those its imports bring.
  session-resolves : ∀ ms {V m b t} → AllSound ms → admit-all [] ms ≡ just V →
    m ∈ ms → lookup b (bring* [] m) ≡ bound t → lookup b V ≡ bound t
  session-resolves ms {V} {m} {b} s p i r =
    lookup-agree (session-agree [] ms agree-[] s p)
      (session-own [] ms p i (lookup-sound b (bring* [] m) r))

------------------------------------------------------------------------
-- Rewrite rules in the current module

-- Replaying imports visits their newly brought events in declaration order.
-- Events already visited are absent from the model. Registering a rule
-- prepends its identity. Imports without registrations leave the list
-- unchanged, including those which bring no events at all.
module RewriteViews where
  data Event : Set where
    register : ℕ → Event
    other : Event
    imported : List Event → Event

  bring : List ℕ → Event → List ℕ
  bring* : List ℕ → List Event → List ℕ
  bring rules (register n) = n ∷ rules
  bring rules other = rules
  bring rules (imported es) = bring* rules es
  bring* rules [] = rules
  bring* rules (event ∷ es) = bring* (bring rules event) es

  data NoRules : Event → Set
  data NoRules* : List Event → Set

  data NoRules where
    other : NoRules other
    imported : ∀ {es} → NoRules* es → NoRules (imported es)

  data NoRules* where
    [] : NoRules* []
    _∷_ : ∀ {e es} → NoRules e → NoRules* es → NoRules* (e ∷ es)

  unchanged : ∀ rules {e} → NoRules e → bring rules e ≡ rules
  unchanged* : ∀ rules {es} → NoRules* es → bring* rules es ≡ rules
  unchanged rules other = refl
  unchanged rules (imported quiet) = unchanged* rules quiet
  unchanged* rules [] = refl
  unchanged* rules (quiet ∷ rest) rewrite unchanged rules quiet = unchanged* rules rest

-- One constructor identity in a checked import. Only the declaring
-- file contributes changes to the mark seen by its importers.
module ConstructorViews where
  data Mode : Set where
    ordinary eta non-eta : Mode

  data Mark : Set where
    defining local : Mode → Mark

  exported : List Mark → List Mode
  exported [] = []
  exported (defining m ∷ es) = m ∷ exported es
  exported (local _ ∷ es) = exported es

  replay : Mode → List Mode → Mode
  replay m [] = m
  replay _ (m ∷ ms) = replay m ms

  insert : List Mark → List Mark → List Mark
  insert [] ys = ys
  insert (x ∷ xs) ys = x ∷ insert xs ys

  -- A local override at any position leaves the imported mode unchanged.
  isolated : ∀ m before override after →
    replay m (exported (insert before (local override ∷ after))) ≡
    replay m (exported (insert before after))
  isolated m [] override after = refl
  isolated m (defining n ∷ es) override after = isolated n es override after
  isolated m (local _ ∷ es) override after = isolated m es override after
