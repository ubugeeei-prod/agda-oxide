# Retain eager tabulation for checked scalar families

For a checked `main : (b : Bool) → F b`, selecting a known constructor
determines the result type and leaf. We tested deferring exact Nat evaluation
until that leaf is requested. The question was whether this pays after the
current backend has established representability of every intermediate in both
arms. The experiment follows the Boolean eliminator and runtime specialization
in sections 4.1 and 14.5 of *Demand-driven checking and JIT language
specification v0.1*. Section 19.2 requires the complete declaration to typecheck.
The backend adds its own admission contract. [Scalar admission](0685_split_scalar_execution.md)

The trial reuses the existing HIR traversal and spends its shared 256 visits
in the original order. A Nat of width at most `w` lies below `2^w`. The maximum
operand width plus one bounds addition. The sum of the widths bounds
multiplication. Saturating subtraction preserves the left operand's bound.
Width zero denotes zero. If a bound exceeds the signed integer's payload
capacity, exact traversal restarts that arm with its original allowance.
This preserves the first failure and includes overflow in an unselected arm.
A successfully bounded arm retains its snapshot and may replay at most its
admitted visits once. Physical visits include this extra work.

In ten paired release rounds the eager implementation was faster in every
round of all four arithmetic preparation workloads. For a single `true`, demand
saved 60 exact operations, spent 60 width operations, and visited the same
222 Nat nodes. For alternating inputs it also visited the 222 nodes once more
to supply `false`. Keep the trial as reproducible patches and use eager
tabulation in the shipped JIT. Whether a range bound already available to
another consumer could change this trade-off remains open. [Measurements and controls](../bench/history/2026_12_12_known_index/README.md)
