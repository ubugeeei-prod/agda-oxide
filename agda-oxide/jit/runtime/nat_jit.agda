{-# OPTIONS --safe --without-K #-}

module nat_jit where

open import nat_jit_plan public
  using
    (Trace; result; guard; Outcome; represented; overflow; reference; either;
    execute; sticky; preservation; Args; empty; push; snoc; bind; last-bound;
    Registers; pair; collect; finish; finish-collect; select; merge;
    merge-zero; merge-suc; predecessor; cases; choose; cases-preserve;
    Transfer; failed-step; answer; tail-call; LoopOutcome; stopped;
    exhausted; resume; tail-reference; TailRegisters; frame; classify;
    exit-loop; loop; tail-native; failure-first; Agrees; loop-preserves;
    tail-preserves; merge-tail; merge-tail-preserves; encode-transfer;
    encode-preserves; encoded; agreement; entry-agreement)

open import nat_jit_emit public
  using
    (Step; apply-step; recursive; advance; advance-preserves; timeout;
    countdown; bottom-up; advance-failed; countdown-failed; initial;
    invariant; AtMost; none; more; add-zero; shift; countdown-preserves;
    bottom-up-preserves; countdown-short; bottom-up-short; both;
    single-split; single-split-preserves; append; bind-tail; rebuild-slot;
    module Fixed; affine; module Example; middle-slot; module Power;
    power-example; Suffix; Exit; return-overflow; return-exhausted; enter;
    dispatch; retire; after-call; suffix-preserves; tail-suffix; fold-suffix;
    skip-timeout; short-suffix; skip-overflow; skip-exhausted;
    increment-power)

open import nat_jit_budget public
  using
    (Run; end; paid; outcome; remaining; spent; accounted; meter;
    meter-preserves; Stage; follow; handoff; spent-together; stop-overflow;
    stop-exhausted; chain; bounded; entry-bound; zero-handoff; guarded;
    inactive; inactive-fuel; bypass; active-accounted; Failure; too-large;
    out-of-fuel; active-first; meter-fold; fold-outcome; fold-cost; module
    Seeded; module Nested; module Rolling; module Fibonacci; fib-six;
    fold-exhausted)

open import nat_jit_stride public
  using
    (recover; associate; swap-sum; zero-distance; module RuntimeStride;
    unit-distance; module Strided; module Reversed; three-apart; Slots; done;
    slot; values; next-call; terminal; rewind; at-seed; same-end; restore;
    module Mixed; mixed-slots; mixed-return; shared-slots; shared-next;
    shared-zero; shared-return; cap; cap-fits; cap-exact; capped-minus;
    minus-sum; times-next; module Decreasing; saturated-return)

open import nat_jit_schedule public
  using
    (module Older; module Recent; bad-seed; add-index; older-even; older-odd;
    recent-positive; recent-zero; module LiveIndex)

open import nat_jit_words public
  using
    (module BooleanWords; module RecordWords; module EnumerationWords; module
    ExactSuccessor; module Division; module RecordFold; swaps-once;
    second-overflows)
