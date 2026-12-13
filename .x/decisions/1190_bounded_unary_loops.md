# Admit a single bounded loop in unary Cranelift programs

Keep the [unary compiler](1160_runtime_naturals.md) call-free. Share
one structural check for executable mappings, host objects and CLIF
dumps. Preserve the existing single-block shape and admit one more
shape for callers that need repeated work over runtime inputs. The
16,384-word command limit, 2,048-value limit, function count and
publication checks are unchanged. No new commands or ABI are needed.

The [Rust reader](../../lib/cranelift/bridge.rs) already requires
unique value definitions and a single terminator per block. Require
exactly four blocks in order for the loop.

1. Start jumps to the header with a local constant from 1 to 4,096 as
   the first argument. The remaining arguments are caller state.
2. Header branches to body or exit. The condition must be the result
   of a bitwise AND whose right operand compares the first header
   parameter unequal to zero. All three producers, including the zero
   constant, must be in the header. The caller controls the left
   operand. A false comparison makes the whole condition zero.
3. Body jumps to the header with that same parameter minus one as the
   first argument. Both subtraction and constant one must be local.
   The subtraction cannot underflow because the body is unreachable
   at zero. This is the only backedge.
4. Exit returns any valid operand. Only the caller decides how to
   represent a stopped or exhausted computation.

Follow actual operand ids. Finding a matching instruction elsewhere
would allow an unused decrement or guard to disguise a different
transfer. Local producer searches scan a bounded number of instruction
lists without another index. Cranelift still verifies operand dominance
and the generated function before any destination receives it.

The [Agda specification](../../lib/cranelift/cranelift.agda) abstracts
the caller state and permits stopping at any header visit. It proves
that reserving one unit per body execution always succeeds and leaves
exactly the exit fuel. Agda 2.8.0 with double checking and ag2o in safe
mode checked the model. It assumes the transfer relation. The eight
Rust tests and nineteen OxCaml cases exercise the implementation,
including malformed command streams, incorrect producer identities,
calls, altered edges, limits, repeated invocation and early exits.
Whether future shapes warrant their own structural check remains open.
