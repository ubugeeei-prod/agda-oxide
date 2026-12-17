# 2355. Resolve pending instances before opening matching path endpoints

In Cubical ZCohomology.Groups.Prelims the argument of a retained call
contains a numeral whose instance is still pending. Comparing the call
to another application of the same head can fall back to expanding the
results before the arguments can agree. In the small regression this
materializes a binary tree. In the library it exhausts the checking
budget during the proof of lem₀.

In lossy mode, before comparing two paths at application exit or after
hidden argument insertion, inspect the retained calls on corresponding
endpoints. Force the expected type to expose the path, leaving the
endpoint operands alone. If either pair has the same function head,
try one ordinary non-final instance pass. Skip solver trials, operand
capture and rewriting. This changes when the checker tries the existing
obligations. It neither assumes the arguments are equal nor bypasses
subtyping. Resolving all obligations on every path eagerly was too
broad and exhausted the budget in an earlier proof.

The reduced tree now fits in 10,000 steps. The full computation still
rejects a changed endpoint. Missing and conflicting numeral instances
are rejected both by Agda 2.8.0 and in all four Ag2O modes. The
[measurements](../bench/history/2026_12_17_cubical_endpoint_instances/README.md)
include the first failing budget below each success. More selective
scheduling by instance dependency remains open.
