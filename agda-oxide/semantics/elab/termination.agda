{-# OPTIONS --safe --without-K #-}

module termination where

open import termination_compare public using (_<_; <-base; <-step; field<constructor; <-trans; deeper; Acc; acc; below-zero; below-suc; <-wf; recurse; fix; module ProjectionDescent)
open import termination_shape public using (module ForcedShape; module PathField)
open import termination_branches public using (module HiddenIndex; module LiteralIndex)
open import termination_inline public using (module InlinedComposition; module InlineSubstitution)
open import termination_reduction public using (module ReduceAway)
open import termination_group public using (module Productivity)
open import termination_calls public using (module GuardDepth)
open import termination_terms public using (module MemberVisits)
