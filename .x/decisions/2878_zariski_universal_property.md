# 2878. Check the universal property of the Zariski lattice

Two remaining expansions prevented checking the last two declarations
of the Zariski lattice universal property.

* Pending-meta search on a pair reached the entire lattice structure
  through a call at an inferred parameter. A diagnostic build spent
  its remaining 74,440,705 steps in that search. Include calls returning
  nonempty constructor values in the bounded retry from
  [2875](2875_nested_record_retries.md) when the last argument is a
  bare variable or a metavariable. Preserve field adoption and request
  another pass on reaching the visit limit.
* Opening DistLatticeStr on the constructed lattice projected its
  proofs while copying the member types. Use the same signature
  readback as [2874](2874_constructed_section_arguments.md) on the
  remaining copies. Checked substitution and the split-specific
  projection case keep priority. Rewriting, operand capture and
  escaping arguments keep the ordinary fallback.

The field must still have the expected index. The remaining work
on the downstream Properties module includes checking Localisation. See the
[measurements](../bench/history/2026_12_20_cubical_zariski_universal_property/README.md).
