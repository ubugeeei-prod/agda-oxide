# Repeated lambda inspections in GroupPath

[Decision 2260](../../../decisions/2260_inspection_depth.md)
compares mvcheck (20c9c8f717ce8f67de9adafaf585cf281fe3e704,
before a comment edit) and depthfinal (same implementation with
depth tracking and the new read rule). Use the [release build and
input protocol](../2026_12_16_inspected_applications/README.md) on
a shared Apple M5 Pro with OxCaml 5.4.0+ox and Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f.

## Default budget

[Raw samples](runs.tsv) are in process order. Every successful
input produced byte-identical output on all four runs. Percentages
compare arithmetic means of two runs per build. The extra branch
in Term.enter can affect unrelated checks. Wall times on the shared
host varied even within a single build.

| Input | Instructions | Peak RSS | User CPU | Wall |
| --- | ---: | ---: | ---: | ---: |
| gp158 | +0.30% | −0.21% | −2.15% | −4.76% |
| Sigma | −0.23% | +0.43% | −0.91% | −14.08% |
| OrderedPair | +0.35% | +0.10% | +5.29% | +3.81% |
| Sum | +0.18% | +0.24% | −3.67% | −35.60% |

## Isolating pre-PathPGroupHom

For gpHom, retain lines 1–54, 139–150, 159–170 and 207–226 of
GroupPath.agda in order. Rename the top-level module to gpHom.
SHA-256 is 4fc9b8bcf0044516180997aa535b0973a5d5b1f8cbe779bcdb3e65390c2db17e.
Agda 2.8.0 accepts this reduced module. Vary only --max-steps.
Each [diagnostic sample](limits.tsv) is a separate process.

At 140 million steps the new checker finishes all 63 definitions.
The old checker exhausts its budget. Peak RSS rises from 706,412,544
to 933,150,720 bytes across these unequal workloads. At 100 million
both exhaust the budget and gpHom uses more memory after the change.
The complete module still exhausts the same 100 million steps in both
builds. No coverage credit or change to production limits.

At 180 million steps the old build still runs out. The new build
finishes again, with 120.2 billion retired instructions against
132.0 billion for the incomplete old run.
