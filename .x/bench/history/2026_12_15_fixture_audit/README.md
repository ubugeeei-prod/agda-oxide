# Fixture license audit

Run the native `verify.exe fixtures` action in fresh processes over the same
52 pinned projects. The before binary uses the substring-copying predicate
from `c510b9a76`. The after binary scans candidate start bytes and compares
the remaining bytes in place. Both use OxCaml `5.4.0+ox` on Apple M5 Pro,
macOS 26.4.1. A baseline warm-up preceded three blocks in before, after,
after, before order. Other development builds were active on the machine.

| Metric (median of six runs per binary) | Before | After |
| --- | ---: | ---: |
| Wall time | 4.105 s | 2.970 s |
| Reported audit phase | 4.105 s | 2.730 s |
| User CPU time | 2.215 s | 1.060 s |
| Retired instructions | 29.08 billion | 7.80 billion |

All runs completed successfully with 52 fixtures. The noisiest pair ran in
10.42 s and 7.80 s. These measurements cover the fixture audit action.
[Raw samples](samples.csv)
