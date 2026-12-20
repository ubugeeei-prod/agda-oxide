# 2886. Probe complete applications in large clause scans

While checking the composition law for algebra equivalences, the
termination scan spent over 28 million steps on each of two solutions.
Most probes of the [shared clause table](2335_clause_visits.md)
visited applications nested immediately to the left of another
application. Storing all these prefixes displaces other subtrees.

Keep the existing table, sampling windows and charges. Probe the
application at the root of a spine. On a miss visit the head and every
argument in the same order, charging the raw walk for every prefix.
Each argument starts a fresh opportunity for a probe. The only shortcut
is still a completed physical match. A possible reference interrupts
the walk before publication.

The test locates a group head and another member inside its argument
after 4,096 long spines. It also exercises exhaustion. How often do
different calls share just a long prefix? See the
[measurements](../bench/history/2026_12_20_cubical_clause_spines/README.md).
