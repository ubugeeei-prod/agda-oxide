# Inspect large Cubical clause solutions without full readback

In Cubical GradedRing.DirectSumHIT, component discovery for `prodComm`
was instantiating all the solved implicit arguments in the body. A
local trace of the old path crossed 6 GiB resident and was stopped.
The [earlier shortcut](2240_clause_reachability.md) required lossy
inference. Enabling it alone still reached the scan cutoff, which
started the same expensive readback.

The ordering argument also holds under ordinary inference. A clause
begins with variables, and an earlier definition cannot unfold to a
later one except through its arguments. Keep the path, capture and
rewriting guards. Still inspect the original instance terms separately.
A possible reference, an unresolved meta or the distinct solution
limit triggers the existing member search.

Reuse the bounded, windowed application table from member discovery
inside a single large clause scan. Only a completed physical match
permits reuse. A potential call aborts the walk before publication.
Syntax references are independent of binder depth, and the scan visits
each closure environment separately. Shape probes still stop at 65,536
visits. After the next 2²³ visits, charge every started block of eight
nodes to the module budget instead of switching to full readback.
Lookups have their own step charge. Exhaustion remains a resource error.

[Results](../bench/history/2026_12_17_cubical_graded_product/README.md)
cover the original module, ordinary checks and a recursive call after
a shared argument. A dependent pair in GradedRing.Base still leaves an
implicit argument open. Can solution construction preserve more sharing?
