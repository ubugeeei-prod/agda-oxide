# Middle types of composed operator sections

[Deferring the first section](../../../decisions/2712_composed_sections.md)
retains the 49 definitions of Data.Sum.Properties and the 22 definitions
of Functions.Equiv.HalfAdjoint in fresh reference, cached, native and
projection checks with one worker each.

[Alternating reference processes](controls.tsv) checked the 24 definitions
of Cubical Mini's propositional truncation Idiom instance. A at
`6c59c3795` and B with the change averaged 2.0875 and 2.0925 seconds
of user CPU and peaked at 158,580,736 and 159,072,256 bytes RSS.
Other checks ran concurrently. Instances (152), elaboration (151),
expression (162), metaprograms (135), definitions (61) and both
differential tests passed. No package path is added.
