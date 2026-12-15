{-# OPTIONS --safe --without-K #-}

module eval_operands where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.List using (List; []; _∷_)
open import eval_fields using (module CurriedProjection)

-- A named helper forwards a macro operand through a simple leaf.
-- The source includes its lexical context. Evaluation may identify
-- different sources, so pair them with fresh leaf bindings by position.
module OperandCapture (Source Value : Set) (evaluate : Source → Value) where
  data Cell : Set where
    cell : Source → Value → Cell

  module Sources = CurriedProjection Source
  module Values = CurriedProjection Value
  module Cells = CurriedProjection Cell

  values : List Source → List Value
  values [] = []
  values (x ∷ xs) = evaluate x ∷ values xs

  tagged : List Source → List Cell
  tagged [] = []
  tagged (x ∷ xs) = cell x (evaluate x) ∷ tagged xs

  -- Align the reversed operand spine with the leaf environment.
  zip : List Source → List Value → Maybe (List Cell)
  zip [] [] = just []
  zip [] (_ ∷ _) = nothing
  zip (_ ∷ _) [] = nothing
  zip (x ∷ xs) (v ∷ vs) with zip xs vs
  ... | nothing = nothing
  ... | just cells = just (cell x v ∷ cells)

  -- Alignment cannot silently truncate either list.
  same-size : ∀ xs vs cs → zip xs vs ≡ just cs → Sources.size xs ≡ Values.size vs
  same-size [] [] cs ok = refl
  same-size (x ∷ xs) (v ∷ vs) cs ok with zip xs vs in rest
  same-size (x ∷ xs) (v ∷ vs) cs () | nothing
  ... | just tail rewrite same-size xs vs tail rest = refl

  -- Binding arguments first and zipping afterwards gives the same
  -- cells as tagging the original operands before binding.
  align : ∀ xs src env cs → zip src env ≡ just cs →
    zip (Sources.bind-prefix xs src) (Values.bind-prefix (values xs) env) ≡
      just (Cells.bind-prefix (tagged xs) cs)
  align [] src env cs ok = ok
  align (x ∷ xs) src env cs ok =
    align xs (x ∷ src) (evaluate x ∷ env) (cell x (evaluate x) ∷ cs) pushed
    where
      pushed : zip (x ∷ src) (evaluate x ∷ env) ≡ just (cell x (evaluate x) ∷ cs)
      pushed rewrite ok = refl

  capture : List Source → ℕ → Maybe Cell
  capture xs i with zip (Sources.bind-prefix xs []) (Values.bind-prefix (values xs) [])
  ... | nothing = nothing
  ... | just cs = Cells.read-slot cs i

  tag-size : ∀ xs → Sources.size xs ≡ Cells.size (tagged xs)
  tag-size [] = refl
  tag-size (x ∷ xs) rewrite tag-size xs = refl

  tag-split : ∀ xs ys →
    tagged (Sources._++_ xs ys) ≡ Cells._++_ (tagged xs) (tagged ys)
  tag-split [] ys = refl
  tag-split (x ∷ xs) ys rewrite tag-split xs ys = refl

  -- The de Bruijn index is the number of operands after x. The
  -- operands on either side may have exactly the same value as x.
  position : ∀ before x after →
    capture (Sources._++_ before (x ∷ after)) (Sources.size after) ≡
      just (cell x (evaluate x))
  position before x after
    rewrite align (Sources._++_ before (x ∷ after)) [] [] [] refl
          | tag-split before (x ∷ after)
          | tag-size after =
    Cells.supplied (tagged before) (cell x (evaluate x)) (tagged after) []

  -- Even given every source in the call, a selector that only observes
  -- the chosen operand through its value must conflate equal values.
  collision : ∀ xs x y → evaluate x ≡ evaluate y →
    (pick : List Source → Value → Maybe Source) →
    pick xs (evaluate x) ≡ just x → pick xs (evaluate y) ≡ just y → x ≡ y
  collision xs x y eq pick left right = unique (move eq left) right
    where
      move : ∀ {u v} → u ≡ v → pick xs u ≡ just x → pick xs v ≡ just x
      move refl proof = proof

      unique : ∀ {result a b} → result ≡ just a → result ≡ just b → a ≡ b
      unique refl refl = refl

module EqualOperands where
  data Syntax : Set where
    literal : ℕ → Syntax
    identity : Syntax → Syntax

  evaluate : Syntax → ℕ
  evaluate (literal n) = n
  evaluate (identity s) = evaluate s

  open OperandCapture Syntax ℕ evaluate using (cell; capture; position; collision)

  -- In a call f 4 (id 4), both arguments evaluate to 4. A helper
  -- forwarding either variable must preserve the respective syntax.
  plain wrapped : Syntax
  plain = literal 4
  wrapped = identity plain

  args : List Syntax
  args = plain ∷ wrapped ∷ []

  first : capture args 1 ≡ just (cell plain 4)
  first = position [] plain (wrapped ∷ [])

  last : capture args 0 ≡ just (cell wrapped 4)
  last = position (plain ∷ []) wrapped []

  data Empty : Set where

  different : plain ≡ wrapped → Empty
  different ()

  no-value-selector : ∀ (pick : List Syntax → ℕ → Maybe Syntax) →
    pick args (evaluate plain) ≡ just plain →
    pick args (evaluate wrapped) ≡ just wrapped → Empty
  no-value-selector pick p q = different (collision args plain wrapped refl pick p q)

-- The leading Bind nodes before a case-tree operation consume one argument
-- each. Grouping two nodes must leave the same state at that operation, or
-- at the first binder without an argument.
module CaseBindPrefix (V : Set) where
  data Stop : Set where
    stop : ℕ → List V → ℕ → List V → Stop

  single paired : ℕ → List V → ℕ → List V → Stop
  single zero env size args = stop zero env size args
  single (suc n) env size [] = stop (suc n) env size []
  single (suc n) env size (a ∷ args) = single n (a ∷ env) (suc size) args

  paired (suc (suc n)) env size (a ∷ b ∷ args) =
    paired n (b ∷ a ∷ env) (suc (suc size)) args
  paired n env size args = single n env size args

  agrees : ∀ n env size args → paired n env size args ≡ single n env size args
  agrees zero env size args = refl
  agrees (suc zero) env size args = refl
  agrees (suc (suc n)) env size [] = refl
  agrees (suc (suc n)) env size (a ∷ []) = refl
  agrees (suc (suc n)) env size (a ∷ b ∷ args) =
    agrees n (b ∷ a ∷ env) (suc (suc size)) args

-- A plain binder prefix ends in the pair and then the point. Projecting
-- slot one gives the same field for every point, regardless of the prefix.
module ConstantPathField (V : Set) (get : V → V) where
  open CaseBindPrefix V using (Stop; stop; single; paired; agrees)

  select : Stop → Maybe V
  select (stop zero (_ ∷ x ∷ _) _ []) = just (get x)
  select _ = nothing

  arity : List V → ℕ
  arity [] = suc (suc zero)
  arity (_ ∷ xs) = suc (arity xs)

  supply : List V → V → V → List V
  supply [] x i = x ∷ i ∷ []
  supply (a ∷ xs) x i = a ∷ supply xs x i

  single-field : ∀ xs env n x i →
    select (single (arity xs) env n (supply xs x i)) ≡ just (get x)
  single-field [] env n x i = refl
  single-field (a ∷ xs) env n x i = single-field xs (a ∷ env) (suc n) x i

  project : ∀ xs env n x i →
    select (paired (arity xs) env n (supply xs x i)) ≡ just (get x)
  project xs env n x i rewrite agrees (arity xs) env n (supply xs x i) =
    single-field xs env n x i
