-- Records and copatterns.
--
-- A record value is given by its fields. Refining an empty hole of a
-- record type writes `record { field = ? ; … }`, one hole per field.
-- A definition by copatterns instead gives one clause per field,
-- written `value .field = …`.

module records_and_copatterns where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)

record Point : Set where
  constructor point
  field
    x : Nat
    y : Nat

open Point using (x; y)

-- 1. Give the fields' values with the constructor `point`.
origin : Point
origin = {! point 0 0 !}

-- 2. Fields are projections: `x p` is the first coordinate of `p`.
moveRight : Point → Point
moveRight p = point (suc (x p)) {! !}

-- 3. Copatterns: one clause per field.
diagonal : Nat → Point
diagonal n .x = ?
diagonal n .y = ?

-- 4. A record type is a goal like any other: refine with `point` and
--    fill both coordinates.
swap : Point → Point
swap p = {! point !}

-- 5. A record of functions: an interface whose fields are operations.
record Counter : Set where
  field
    start : Nat
    step  : Nat → Nat

open Counter using (start; step)

byTwo : Counter
byTwo .start = 0
byTwo .step n = {! !}
