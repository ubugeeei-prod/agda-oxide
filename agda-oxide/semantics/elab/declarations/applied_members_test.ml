let accepts = Source_cases.accepts

let register it =
  it "should pass on the submodules of an applied module it re-exports"
    (fun () ->
      (* What the record module of an applied module still takes are its own
         parameters, so applying the re-export to a record value works.
         Re-exporting a module that still takes its parameters keeps them
         out of the re-exporting module's. Pinned Agda 2.8.0 checks both. *)
      accepts
        {|
module Base (X : Set) where
  record R (A : Set) : Set where
    field get : A → X
  postulate other : X → X

module Core (Y : Set) where
  module B = Base Y
  module Short where
    open B public using (module R)
  module Aliased where
    open module A = B public using (module R)
  module Unapplied where
    open Base public using (module R)
  same : Y → Y
  same y = y

module Use = Core ℕ

read : Base.R ℕ ℕ → ℕ
read r = U.get 0
  where module U = Use.Short.R r

aliased : Base.R ℕ ℕ → ℕ
aliased r = V.get 0
  where module V = Use.Aliased.R r

unapplied : Base.R ℕ ℕ → ℕ
unapplied r = Use.Unapplied.R.get r 0
|})
