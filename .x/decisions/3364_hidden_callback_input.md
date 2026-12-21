# 3364. Wait for the hidden input of a local callback

The callback in a locally inferred pair map can have an implicit
first parameter. When an explicit lambda applies its own input,
wait for the next operand if the second domain is a flexible
family applied to that fresh parameter. Use the ordinary delayed
lambda checks in unique mode. Exclude irrelevant and erased
parameters, faces, capture and rewriting.

Which equations between projections can determine the next
pattern without splitting the wrong record? See the
[measurements](../bench/history/2026_12_21_hidden_callback_input/README.md).
