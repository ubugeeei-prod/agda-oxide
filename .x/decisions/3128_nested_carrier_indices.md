# 3128. Refine the carrier of a nested record in an index

Let equality determine a closed datatype in the first field of the
first component of a record. Require eta at both projections and
check the replacement type against the expected universe. Reject
metavariables, free variables and terms beyond the bounded read scan.
Renew both dependent telescopes as for a constructor refinement.

How should the with-function carry a sibling whose domain depends
on the new carrier? See the
[measurements](../bench/history/2026_12_21_nested_carrier_indices/README.md).
