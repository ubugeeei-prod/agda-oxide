# Share inferred constructor arguments across alias uses

Graded Type Theory's Inequality now checks the opaque signature
at 893:3. The next failure is the literal pattern at 988:9.
The reference evaluator takes 30.76 s user to get there. This
partial run adds no paths to the inventory.

[61 examples](examples.tsv) compare Agda 2.8.0 with double
checking, the initial behavior at `46c6b4c8d` and the combined
change on `6d90ca8d1`. They include inconsistent uses formerly
accepted, a constrained implicit formerly left open, a private
alias and aliases of functions. The resulting accept/reject
decisions all agree. Eleven further top-level examples agree
in all four modes. Lint and 1,960 named tests passed.

[ABBA runs](controls.tsv) compare `6d90ca8d1` (rf166n) to this
change (gl169n) with a 650-definition input and a variant that
fails at 653:11. Both results and the rejection text match.
User time was 0.01 s throughout. Maximum RSS on the positive
case was 25,477,120 bytes for both builds. The initial baseline
took 0.11 s elapsed and its repeat took 0.02 s.
