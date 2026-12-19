# Opaque instances in record modules

[Checking warnings at registration](../../../decisions/2721_opaque_record_instances.md) moves Cat.Diagram.Initial and
Cat.Diagram.Terminal from the instance block on line 34 to the pending
H-Level search in Data.Truncation.Propositional.Properties on line 227.
Neither path is counted.

[Fresh release runs](controls.tsv) of Cat.Morphism in reference mode
with one job checked 125 definitions each. A at feb0081b8 averaged
4.2625 seconds of user CPU with peak RSS of 203,325,440 bytes. B with
the warning change averaged 4.21 seconds and peaked at 203,603,968
bytes. Other work ran concurrently.

Declaration warnings (19), stopping warnings (6), instances (153),
elaboration (151), interval differential (1) and definitions (61) passed.
