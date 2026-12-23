# Recover dependent evidence after fixing a middle index

The middle component of an inversion result can be determined by
the first. Evidence in the remaining suffix can still depend on both.
Model the result with two dependent sums in `context_pairs.agda`.
Transport the suffix along the supplied equality and feed the first
index and that suffix to a specialized function. Equality elimination
shows this agrees with the original function on each permitted triple.

The proof uses neither uniqueness of identity proofs nor an equality
test on constructors. It specifies the specialization. Recognizing
valid projection paths in the elaborator remains a separate executable
obligation.

Upstream Agda accepted the file under `--safe --double-check`.
All four safe evaluator modes at 88202aa3e checked ten definitions.
