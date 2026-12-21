# Check for required parts before reporting a mixfix conflict

In the Graded Type Theory erasure relation, two declarations of
`_⊢_⇒_` disagree on precedence. The application at 105:27 uses
`_⊢_∷_`. The release build on `588fd4aa3` with this change checks
276 definitions in reference mode in 66.64 s user with peak RSS
of 3,329,277,952 bytes. The runtime used `OCAMLRUNPARAM=o=35`.
Agda 2.8.0 checked the pinned file in 37.31 s elapsed.

[Sixty-two cases](examples.tsv) compare all four evaluators with
Agda 2.8.0 with double checking. All 36 rejections and 24 of the
26 acceptances agree. Two existing rejections remain. In goc24
an unrelated operator separates two spellings. In goc27 a neighbor
at the same precedence excludes one possible parse. The presence
test alone cannot eliminate either ambiguity.

[ABBA controls](controls.tsv) compare `base184` with `go184n`.
For 4,096 qualified applications both check 4,100 definitions.
Mean user time increased from 0.055 to 0.065 s. One candidate
run took 1.18 s elapsed. Peak RSS fell from 34,914,304 to
34,799,616 bytes. Both rejected the final ambiguous application
at 8211:11 in the negative control. Mean user time changed from
0.065 to 0.060 s and peak RSS from 35,356,672 to 35,340,288 bytes.
Lint and 1,962 native cases passed.
