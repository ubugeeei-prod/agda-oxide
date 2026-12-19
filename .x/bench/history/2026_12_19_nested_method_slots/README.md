# Nested method arguments after a clause split

[The slot comparison](../../../decisions/2711_nested_method_slots.md)
was exercised on Cubical Mini's propositional truncation Idiom instance.
[Alternating fresh reference runs](controls.tsv) checked 24 definitions
each with one worker and default limits. A at `58231494b` and B with
the change averaged 2.115 and 2.1175 seconds of user CPU, peaking at
158,859,264 and 158,466,048 bytes RSS. Other processes ran concurrently.

Instances (152), elaboration (151), expression (161), metaprograms
(135), definitions (61) and both differential tests passed.
No new package path is counted.
