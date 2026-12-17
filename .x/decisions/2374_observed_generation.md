# Give the pending observation fixture its store generation

The observation test supplies an already computed variable to isolate
field and spine traversal. After 34af1f9dc a cached value also carries
the generation of the store that computed it. The old fixture failed
to compile against that representation.

Use the observing store's generation for that value. This preserves
the hit and the retained-call assertions. The application tests exercise
recomputation on a fork. The release evaluator passed all 181 cases
and the core formatting check passed. No production code changed.
