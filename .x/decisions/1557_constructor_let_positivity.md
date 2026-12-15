# 1557. Substitute constructor lets while mutual functions remain opaque

In the [early selector example](1542_early_mutual_selectors.md), replace
the constructor with the following declaration.

```agda
c : (let b = true in F b (D false)) → D true
```

Agda 2.8.0 with `--safe --without-K` still reports
`NotStrictlyPositive` in the second argument of `F`. At `2a96031b7` all
four Agda Oxide evaluators accepted it in 61 steps. A local binding
caused the checker to use the stored field type, which had reduced
`F true` to the identity before positivity could inspect the other
clause. This discrepancy in conservative checking demonstrates no
contradiction. Selecting `false` exposes the actual negative occurrence.

## Keep the substitution order

[Positivity](../../agda-oxide/semantics/elab/datatypes/positivity.ml) retains the
written field when its local definitions are simple lets and a mutual
function may be in scope. Follow the lets in the existing dependency
graph so a local alias still connects the constructor to its selector.
When normalising the field, leave simple lets readable while the selector
and other mutual functions are opaque. Reuse the stored substitution
when the block so far contains only this datatype and its preceding
constructors. This takes a comparison of existing identifiers and the
constructor ordinal. Pattern bindings and other generated definitions
keep their previous treatment. Whether they need separate handling
remains open.

The existing evaluator and graph budgets cover the extra work. The
[tests](../../agda-oxide/semantics/elab/datatypes/positivity_test.ml) check both
choices, both declaration orders, two aliases and an entire field bound
by a let. All four modes still accept a selector completed outside the
group, a local constant that discards a negative operand and a positive
second clause. The latter succeeds at 94 steps and reports `Resource` at
93 in the initial fix. See the follow-up below for the current cost.
Separate probes of direct recursion under erased and irrelevant
binders agreed with pinned Agda for both signs.

## Cost on accepted inputs

On Darwin arm64 with OxCaml 5.4.0+ox, alternate five process pairs
before and after the change. Check the positive second clause
`F false X = Bool → X` with the local flag above, and the closed selector
with `let G = F true in G (D false)`. Each input returns five declarations.
After ten warmup rounds, sum CPU time around `Check.run` for 250 rounds
of all four modes. Measure reference bytes per call with
`Gc.allocated_bytes`.

| Input | Steps | Bytes | CPU ms per 1,000 checks |
| --- | ---: | ---: | --- |
| Mutual, before | 61 | 165,504 | 60.597, 61.418, 61.603, 60.571, 60.383 |
| Mutual, after | 94 | 171,144 | 61.974, 62.796, 61.308, 64.957, 64.390 |
| Closed, before | 61 | 158,832 | 60.295, 58.782, 58.999, 59.684, 60.629 |
| Closed, after | 61 | 158,728 | 61.458, 57.940, 58.387, 59.000, 58.395 |

The additional mutual check costs 33 steps and 5,640 bytes here.
Median CPU time rose 3.6% for the mutual input and fell 2.2% for the
closed input. In five further pairs of 250 rounds without warmup,
`/usr/bin/time -lp` measured median retired instructions of 911,255,832
and 939,279,817 for the mutual input and 901,701,657 and 902,807,798
for the closed input. Median peak memory changed from 14,467,480 to
14,287,232 bytes and from 13,762,944 to 13,779,376 bytes respectively.

All 26 pinned PLFA modules in all four modes kept their declaration and
step counts. Total allocation rose from 75,252,425,600 to 75,253,425,280
bytes in the first version with heap callbacks. Borrowing both traversal
callbacks for the duration of their walks brought it to 75,149,585,184
bytes. CPU time for one pass went from 44.87 to 45.85 seconds.

## Follow-up on chains of private aliases

At `575bbfc03`, computing a separate occurrence summary for every
simple let walked all prefixes of a chain. Preserve the nodes, edges
and clause scans, including occurrences through lets inside a function
body. Skip only the backward searches whose sole result would be a
private let's own parameter summary. Every datatype and ordinary
function still gets its own search.

For `let alias1 = F true in …` followed by an application of the last
alias to `D false`, 1, 8 and 32 aliases took 106, 337 and 2,245 steps.
The same chains now take 96, 173 and 437 steps. The local flag above
now takes 92 steps. The four-mode tests check the 8-to-32 growth bound,
the exact budget and one step less, and the opposite variance both
through the chain and inside a selector clause. All 57 four-mode probes
retained their verdicts and diagnostics.

Repeat the same five-pair procedure against `575bbfc03` for the positive
chains. The short and long inputs return five and 36 declarations.

| Aliases | Bytes per reference check | CPU ms per 1,000 checks |
| --- | ---: | --- |
| One, before | 171,176 | 115.900, 105.967, 112.025, 116.375, 116.552 |
| One, after | 169,928 | 112.221, 110.348, 107.369, 111.651, 107.472 |
| 32, before | 569,920 | 340.988, 324.712, 325.059, 327.294, 343.821 |
| 32, after | 367,048 | 264.915, 248.143, 242.586, 241.976, 231.410 |

Median CPU time fell 4.8% and 25.9% respectively. With one alias, median
retired instructions fell from 954,009,657 to 952,221,605 and peak memory
stayed at 13,992,368 bytes. With 32 aliases, median instructions fell
from 3,173,325,991 to 2,376,476,042 and median peak memory rose from
14,156,184 to 14,483,888 bytes.

The 104 PLFA checks retained all declaration and step counts. Allocation
fell from 74,874,841,888 to 74,873,597,888 bytes. Separate passes took
44.62 and 68.45 CPU seconds under changing workstation load. Repeating
with one process per module and alternating which build ran first on
each pair gave 60.27 and 59.83 CPU seconds. Total retired instructions
across the 26 processes rose from 445,139,926,101 to 445,349,768,185.
The largest peak rose from 235,618,856 to 240,189,992 bytes.
