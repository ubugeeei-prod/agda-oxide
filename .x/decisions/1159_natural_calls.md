# 1159. Specialize direct calls in closed natural entries

The previous AOT path rejected a checked call to a wrapper around addition.
Compile earlier first-order functions, including decreasing self calls, to
private Cranelift functions. Keep the zero-argument `agx_entry` ABI and the
host's checked natural range. Runtime arguments for arbitrary exported
functions and mutual recursion remain outside this change.

## Admission and emission

- Validate natural constructors, builtin arithmetic and signatures through
  Scalar. Refuse erased, implicit and higher-order arguments, active rewrite
  rules, undeclared bodies, unsupported trees and later references.
- Parse both branches of each constructor split before emitting code. Count
  tree slots from the oldest binding, and translate to the newest-first
  variable index. A successor introduces a predecessor before subsequent
  arguments. An unreachable postulate still prevents lowering.
- Keep the original arguments as I64 parameters, each paired with its
  statically checked magnitude. At each call site emit a private function
  and a direct call. The selected case is fixed by the known arguments.
  Only a strictly decreasing tuple permits another self specialization.
  The resulting native call graph is acyclic.
- Cap each of admission and emission at 256 visits. Charge each application
  in a spine. A call of arity k adds 12 + 2k words across its new declaration,
  block, return and call instruction. The upper bound of 14 words per visit
  plus the 12-word entry fits in the existing 8,192-word buffer. This keeps
  recursion bounded even for a large literal argument.

## Verification

[Agda witnesses](../../agda-oxide/aot/lower_nat.agda) cover a ternary helper,
nested calls, separate subtraction specializations, an accumulator and
paired splits. The diagonal lemma concerns the source definition. The
[executable tests](../../agda-oxide/aot/lower_nat_test.ml) link the objects
and check the results, CLIF calls, 64/65 parameter boundary, overflow in a
discarded operand, nondecreasing recursion and the visit limit. These do
not establish an end-to-end compiler refinement.

On Apple arm64 at d944ba1f, `main = triangle 5 (square 3)` failed admission.
The changed compiler produced an 808-byte object and a linked program
printing 24. Agda 2.8.0 with `--double-check` checked the source. An
independent control, `main = (8 + 9) * 3 - 9` using qualified builtin
operations, produced byte-identical 352-byte objects on both builds.
Five alternating process pairs using `/usr/bin/time -lp` on `ag2o build
object` gave median retired instructions 53,621,383 → 53,839,452 (+0.41%)
and median maximum RSS 11,599,872 → 11,550,720 bytes. These include the
complete CLI process. There is no measured speedup claim.
