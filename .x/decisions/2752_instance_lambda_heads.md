# 2752. Inspect macro lambdas after solving instance premises

A reflected application may be waiting on an instance argument when
it is stored as the solution of the macro hole. If that blocker is now
solved, force the application and inspect a resulting lambda with the
same bounded head check as a direct solution. Keep the existing refusal
for uncertain heads and marked constructors. Agda's recordRHSToCopatterns
only translates a constructor after clause expansion.

The reduced choice example now agrees with Agda 2.8.0 on the computed
color and rejects the other color. The transparent inline box negative
case remains covered. Data.Bool.Properties reaches the second witness
at line 84. See the
[control](../bench/history/2026_12_19_instance_lambda_heads/README.md).
