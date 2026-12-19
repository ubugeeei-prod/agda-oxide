# 2693. Keep record constructor signatures for proof tactics

A tactic on the last field of `mkFactors` needs the equality head
before normalizing its goal. Data constructors already register their
written domains. The record constructor has the checked telescope
in field order, but it was missing from that lookup.

Register the same closed term for nonempty records. This shares the
term already used by the constructor. The reflection query still
requires the projected domain to agree with the checked type and
withholds unrecoverable arguments.

Agda 2.8.0 and the checker accept a third field proving that the
first field is zero and reject the same proof after replacing zero
by one. [The fundamental theorem](../bench/history/2026_12_19_prelude_factorisation/README.md)
checks the case with a list, a dependent proof and a final equality.
The remaining Agda Prelude modules depend on coprimality notation.
