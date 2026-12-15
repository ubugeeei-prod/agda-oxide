# Direct kernel references in elaboration

Compared development ag2o executables built with pinned OxCaml 5.4.0+ox
on 632ed2746 (old) and with decision 1616 applied (fmt). Each process
checked all 118 elaborator specifications in one invocation on a shared
Mac. The module directory was still flat for both builds.

```
/usr/bin/time -lp ag2o check --safe --jobs 1 --include lib/proof_prelude agda-oxide/semantics/elab/*.agda
```

All 40 runs exited successfully and stdout matched the baseline byte for
byte. The executable text sections differed. The tables record process
time in seconds, retired instructions and peak memory in bytes. Each
successive pair reverses the order. The repeat began with the new build.

| Median paired change | [8 pairs](samples.csv) | [12 pairs](repeat.csv) |
| --- | ---: | ---: |
| Wall | +10.63% | +1.22% |
| User CPU | −0.66% | +2.09% |
| Instructions | +0.003% | −0.011% |
| Peak memory | +0.31% | −0.47% |

The new executable took longer in 5 of 8 and 6 of 12 wall comparisons.
The repeat's median wall times were 0.81 s before and 0.80 s after.
The paired changes above use individual ratios. No stable speedup was
established. The reason for the change is visible ownership of the API.
