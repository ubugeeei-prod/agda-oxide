# Skip worker initialization for an empty parallel map

The worker count is bounded by the number of items. The empty list previously
entered the serial path and called `init` even though the resulting state
had no item to process. The initializer is allowed to build scratch storage
or use synchronized mutable state, so the extra call is observable.

Return the empty list when the validated worker count is zero. A native
regression test counts the calls and confirms zero. Another case checks that
an invalid worker limit still raises on empty input.
