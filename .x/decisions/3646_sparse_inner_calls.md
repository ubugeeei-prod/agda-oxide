# Keep scoped inner calls in an oversized solution

In Equality's `Modality/Has-choice.agda`, the application of
`Is-equivalence≃Is-equivalence-∘ˡ` at 1411:86 left a function open.
The first attempt to read its solution reached the expanded node
limit at composition, then at `η-cong`. Retaining either whole call
exposed a section argument outside the inverse. Quoting the image
showed that the resulting expression only used in-scope variables.

After an oversized unfolding and an escaping original call, retry
the image once for a direct sparse inverse in ordinary unique mode.
A nested call may keep its name only after checking its entire spine.
If the spine escapes, read its image with the remaining nodes. All
nested work shares this pass's 8,192 nodes. Leave failed attempts
unsolved and charge the work to the original checking budget.

The tests cover an inner name with a large image, escapes in the
inner and remaining arguments, occurrences of the target and a large
tail. Move the unchanged free-variable walk into a private module to
keep the renamer under the file limit. The Agda model proves repeated
support does not change membership and illustrates why depth matters.
A native test visits the same shared term under a lambda and outside it.

The workspace check passed 9,391 tests and 477 safe specifications.
Both tactics, Left-exact and Box-cong passed again in reference mode.
All four release modes checked 2,025 definitions of Has-choice. The
first external memory guard interrupted Commutes-with-Erased. The
reference replay succeeded at a peak of 3,702,374,400 bytes with
the same checker limits. Can its quotation use less memory?

Substitution used 4.6% and then 0.2% more user CPU. Function-universe
used 1.4% less and then 1.2% more. Mean instruction counts changed
by less than 0.4% in each comparison.

See the [control measurements](../bench/history/2026_12_23_sparse_inner_calls/README.md).
