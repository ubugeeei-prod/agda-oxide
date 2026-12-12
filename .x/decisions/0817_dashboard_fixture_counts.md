# Reconcile fixture counts before rendering the dashboard

A regression test reproduced a dashboard showing 2,919 files for a report
whose sole fixture accounted for 2,918. The summary passed its own bounds
check. Following decision 0654, keep incomplete checks visible and check
the available evidence before rendering.

When a report includes fixtures, each must have a distinct nonempty name
and at least one file. Debit accepted, rejected and each incomplete outcome
from its declared size. Debit each fixture's size, accepted and incomplete
counts from the summary. Requiring each balance to reach zero catches both
missing and excess work without overflowing an accumulated sum. Warnings
are an optional subset of accepted files. Keep supporting summary-only
inputs used by the CLI tests. This check cannot validate individual outcome
files or establish that a run covered every pinned fixture.

The Agda model previously ruled out all incomplete checks, contradicting
the displayed snapshot. It now proves that a successful debit preserves
the total and a clean, fully accounted incomplete count is eligible. This
models one counter. Refinement of the renderer remains open.

All eight dashboard tests and benchmark formatting passed. Upstream Agda
and all four agx evaluation modes checked the safe model. A local renderer
probe accepted all three retained full reports at 26dcda41. With the
displayed verification metadata (138 modules and 4,370 cases), the
c4bb382e report and the retained serial samples reproduced the tracked SVG
byte for byte. The probe did not run a new full verification.
