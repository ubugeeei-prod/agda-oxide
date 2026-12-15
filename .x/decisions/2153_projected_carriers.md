# 2153. Resolve projected carriers before applying a variable

In nested dependent sums the type of a variable can be a field of
pending instance evidence. Candidate collection checks earlier variables
for instance fields, so the type of an older variable can also block a
younger search. A projected path must reduce before choosing between
interval application and function application.

For an applied flexible type containing a projection, try its relevant
instance goal. If it waits, inspect the captured context from oldest to
newest. Only earlier projected heads with pending relevant evidence can
trigger further searches. Charge each inspected domain and elimination
and retry once after progress. Keep candidate selection and conversion
in the existing solver.

A nested carrier now admits a function application. A wrong argument,
a non-function carrier and competing instances still fail in Agda 2.8.0
with double checking and all four Ag2O modes. Kitcat's Core.Kan moves
from line 134 to an independent endpoint failure at 279. It contributes
no coverage here. See the [control measurements](../bench/history/2026_12_16_projected_carriers/README.md).
