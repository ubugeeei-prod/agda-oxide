# Name, locate and adjust the limits a check runs into

A user generating large proofs reported three obstacles. A file with more
than 1,000,000 tokens could not be checked at any setting. The 64 MiB of
source per check, imports included, was fixed as well. A check that ran out of steps
pointed at 1:1, and the token limit gave the same message.

- The default token limit is a quarter of `--max-bytes`, and never below the
  former 1,000,000. With the default 16 MiB it is 4,194,304 tokens, whose
  packed storage takes 52 MiB. Raising `--max-bytes` raises both.
- `--max-total-bytes` sets the total for an input file and its imports. The
  default stays at 64 MiB.
- Byte, token and nesting limits have their own messages.
- Running out of steps in the root file is reported at the last position the
  check recorded, as was already done for [imports](2284_per_module_step_budget.md).

The limits remain bounds on externally driven work, so none is removed. An
interface cache that would avoid reading imports again is not part of this
change.
