# Check overlap directives inside opaque instances

Instance membership follows the enclosing declaration level. Opacity
restricts reduction of the body. Admit the four overlap directives
beside direct signatures and clauses inside a nonlocal opaque instance
block. The existing pragma checker still resolves every name and
checks instance membership and duplicates. Do not admit arbitrary
pragmas through this rule.

An instance constructor is a record directive. Count it together with
ordinary constructors and let the instance checker inspect the checked
constructor telescope. This distinguishes a record without fields from
one with an explicit field. Mark erasure on generalizable signatures,
leaving each variable's sort and uses to the normal checks. Inside an
opaque clause with no right-hand side, visit named hidden arguments
when recognizing absurd patterns. Bodies on absurd clauses remain
subject to the fatal warning.

[Checks](../bench/history/2026_12_16_hlevel_and_empty/README.md) include
two original Mini modules and fourteen controls. Unit.Base still has a
separate conversion failure on a path of units.
