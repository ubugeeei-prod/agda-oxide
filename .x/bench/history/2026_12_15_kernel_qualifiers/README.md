# Kernel qualifier comparison

On a081e58c4, build the development profile with the workspace compiler
(OxCaml 5.4.0+ox). Run eval_test.exe and unify_test.exe in separate
processes with AGX_TEST_PROGRESS=1. Use /usr/bin/time -lp and compare
the complete output with the corresponding original suite byte for byte.
Each group has ten pairs, alternating the order in successive pairs.
The machine also ran other development work.

| Suite | Version | Paired wall | User CPU | Instructions | Peak bytes | Slower wall pairs |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Eval | [Initial](eval.first.csv) | +1.79% | +4.95% | −0.033% | +0.61% | 5 |
| Unify | [Initial](unify.first.csv) | +1.72% | +1.67% | −0.069% | −0.43% | 5 |
| Eval | [Final](eval.csv) | 0% | 0% | +0.011% | −0.04% | 4 |
| Unify | [Final](unify.csv) | +2.00% | +2.08% | −0.040% | −0.15% | 5 |

The initial alias trial still used Constructor_tag and Face_slots at
call sites. The final runs also scope Tag, Slots and Rigid inside their
consumers. Percentages are medians of within-pair changes. The timers
resolve only hundredths of a second. The final original and candidate
wall medians were 0.165 and 0.170 s for Eval, 0.225 and 0.230 s for Unify.
Neither suite demonstrated a consistent speedup. Each of the six
100,000-iteration allocation controls retained the same 80-byte total.
All 140 evaluator and 252 unifier cases matched on every comparison.
