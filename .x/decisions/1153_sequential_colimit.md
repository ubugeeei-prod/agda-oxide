# Check composition and transport in the sequential colimit

In Cubical.HITs.SequentialColimit.Properties at f92da774 two
definitional equalities blocked the file. Both follow the constructor
rules of Agda 2.8.0 in
[Primitive.Cubical](../fixtures/git/agda/src/full/Agda/TypeChecking/Primitive/Cubical.hs),
in particular `allComponentsBack` and `compData`.

## Compose successors

At 117:88 the shifted eliminator compares `alg-path (suc k) n i`
with `suc (alg-path k n i)`. Handle a homogeneous composition at Nat
on the two complementary faces of one variable. Require a successor
base and a primitive partial union on the same two faces. Both branches
must expose a successor under a fresh wall coordinate and a fresh proof
argument. Retain the union in its original order with both predecessors
and compose them over the predecessor of the base. Endpoint evaluation
still takes precedence. [Decision 1285](1285_literal_walls.md) later
extended the rule to any system and to numerals.

Open the wall above its live captures and the variable of the extent.
Quote the union prefix under the coordinate and each predecessor under
both binders. Charge for rebuilding the environment, use the existing
metered bound and quotation traversals, and enter a depth frame around
each natural composition. The recursive call passes through the regular
composition step. The [SuccessorWall proofs](../../agda-oxide/semantics/core/eval/eval.agda)
establish that the abstract slot bounds separate the captures and the
extent from the two binders, and that cancelling a common successor
preserves the base condition at each wall. They assume the live capture
analysis covers every read.

## Transport a payload at a natural index

At 469:37 the constructor `incl` carries a hidden natural followed by
a value in the projected family at that number. For a fixed telescope
of rigid parameters or closed levels, the natural is unchanged by
transport. Instantiate the next domain at the actual index. Require
a projected family application, relevant non-erased fields and universe
evidence on the second arrow. Use the recorded domain level to transport
the payload along its constant type line. A constant type line can still
require a nontrivial transport. Capture that type and level as values
because the index can come from a larger context than the family.
General dependent transport with a varying first field remains open.

The [source tests](../../agda-oxide/semantics/elab/driver/elab_test.ml)
change each of the three paths in turn while preserving every corner,
and separately remove the required payload transport. See the
[oracle checks and cost comparison](../bench/history/2026_12_14_sequential_colimit/README.md).
