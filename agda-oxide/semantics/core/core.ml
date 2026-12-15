(* The kernel as one interface: terms and the store, evaluation, conversion
   with metavariables, and display. *)

(* Preserve the original flat interface. In particular, Eval and Unify
   each have their own Faces, Interval and Paths. *)
include Term

include (
  Eval :
    module type of struct
      include Eval
    end
    with module Application := Eval.Application
     and module Clauses := Eval.Clauses
     and module Deferred := Eval.Deferred
     and module Faces := Eval.Faces
     and module Fields := Eval.Fields
     and module Function := Eval.Function
     and module Glue := Eval.Glue
     and module Identity := Eval.Identity
     and module Interval := Eval.Interval
     and module Levels := Eval.Levels
     and module Limits := Eval.Limits
     and module Literals := Eval.Literals
     and module Naturals := Eval.Naturals
     and module Operands := Eval.Operands
     and module Paths := Eval.Paths
     and module Primitives := Eval.Primitives
     and module Projection := Eval.Projection
     and module Quotation := Eval.Quotation
     and module Readback := Eval.Readback
     and module Rewriting := Eval.Rewriting
     and module Sealed := Eval.Sealed
     and module Transport := Eval.Transport)

include Rename

include (
  Unify :
    module type of struct
      include Unify
    end
    with module Arguments := Unify.Arguments
     and module ClauseHeads := Unify.ClauseHeads
     and module Conversion := Unify.Conversion
     and module Faces := Unify.Faces
     and module Inference := Unify.Inference
     and module Injectivity := Unify.Injectivity
     and module Interval := Unify.Interval
     and module LevelOrder := Unify.LevelOrder
     and module Metavariables := Unify.Metavariables
     and module Paths := Unify.Paths
     and module ProjectedSystems := Unify.ProjectedSystems
     and module Sorts := Unify.Sorts
     and module Spines := Unify.Spines
     and module Trials := Unify.Trials
     and module Variance := Unify.Variance)

include Print
