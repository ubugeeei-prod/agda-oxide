# Recognize record module exports and typed quantities

An open in a record module exports its members just as a named module
does. Mark the public tokens of that opening. Plain imports and opens in
a private block still require their own checks. For typed declarations
with no tactic and arrows on the right hand side, mark the single
quantity consumed by the parser. This does not affect the elaborator's
checks on use of erased identifiers.

[Controls and package runs](../bench/history/2026_12_16_record_exports/README.md)
include an upstream diagnostic difference on clause attributes. The
grammar would have to retain a misplaced clause attribute separately
from the signature's quantity to recover after this warning.
