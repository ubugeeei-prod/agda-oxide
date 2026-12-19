# Polymorphic variables in reflected arguments

[Preserving the checked variable](../../../decisions/2724_reflected_polymorphic_variables.md) lets Structures.Base check its
generated Total-hom isomorphism. It reaches a warning check on line
135 from line 32. The module remains outside the count.

[Alternating reference processes](controls.tsv) checked 125 definitions
of Cat.Morphism with one job. A at c64dad2e8 averaged 4.25 seconds of
user CPU with peak RSS of 203,423,744 bytes. B with the change averaged
4.2175 seconds with a peak of 203,816,960 bytes, up 393,216 bytes.
Other checks ran concurrently.

Quotation (34), head instances (1), head operands (10), head application
(5), instances (154), elaboration (151), expression (162), metaprograms
(135), definitions (61) and both differential tests passed.
