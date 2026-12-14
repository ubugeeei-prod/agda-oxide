# Inductive data in native code

The [unary compiler](../../agda-oxide/semantics/jit/runtime/nat_jit.ml) represents naturals,
Booleans and [small records](1322_small_records.md) as machine words. Lists,
trees and user data with several constructors and recursive fields have no
bounded size, so native code needs a heap. This record fixes the layout,
the memory strategy, the resource bounds and the output, and how native
code shares a lowering with the planned JavaScript and Wasm backend.

## One erased IR for every backend

The JavaScript and Wasm lane ([decisions 1328](1328_agda_libraries.md) and
[1332](1332_typed_declarative_ui.md)) will erase types and proofs and lower
checked case trees to an untyped IR. That IR is not in the repository yet.
Native code should consume the same IR instead of a second lowering of
checked HIR. Two lowerings would disagree on erasure, on the order of
argument evaluation and on which programs they accept. The native
compiler's word representations and loop schedules become analyses over
the shared IR.

The native side needs these properties from the IR, which also suit
JavaScript and Wasm:

- **Erasure is explicit.** Irrelevant and erased arguments, types and
  proofs are removed, and every remaining value is relevant. The unary
  compiler already passes placeholders for
  [irrelevant arguments](1315_irrelevant_recursion.md). The shared pass
  replaces that.
- **Case trees stay case trees.** A case names a datatype, scrutinizes one
  variable and has one arm per constructor, with the fields bound in order
  and absurd arms marked. Native folds and loops are recognized from this
  shape, exactly as they are recognized from HIR case trees today.
- **Builtins stay recognizable.** Naturals and their arithmetic, the
  comparisons and the division helpers remain primitive operations with
  their checked equations, not unfolded definitions.
- **Constructors carry their datatype and ordinal.** A record has one
  constructor, so a backend may flatten it to words, as native code does.
- **Calls are first-order after lambda lifting,** with an explicit closure
  form for the rest. Native code refuses closures in its first slices.
- **Evaluation order is fixed.** Arguments are evaluated left to right
  before a call, which matches the current natural lowering, where an
  overflow in an unused argument rejects the call.

Until the IR exists, the native data lowering in this record works on
checked HIR through the same narrow interface the unary compiler uses
today: constructor layouts, case trees and builtin equations. Its
admission checks are written so that each corresponds to one IR form,
which makes the port a change of input type rather than of design. When
the IR lands, the native compiler should first run its existing natural
tests through it and confirm identical objects before admitting data
through it.

## Representation

- **Naturals, Booleans and small records** keep their word
  representations. Data never contains a natural in any other form.
- **A constructor without fields** of a datatype with several constructors
  is the immediate word `2·ordinal + 1`. An odd word is never a heap
  reference, so no nullary value allocates.
- **A constructor with fields** is an even word: the byte offset of a cell
  from the start of the run's arena. The cell holds a header word with the
  ordinal, followed by one word per field in order. A record field is
  flattened into consecutive words. Offsets, not addresses, appear in
  values, so an object file and the JIT share the layout and a value
  cannot point outside its arena.
- **A case** reads the scrutinee. An odd word selects a nullary arm by its
  ordinal. Otherwise the arm comes from the header, and each field is a
  load at a fixed offset from the cell. Typing guarantees that the
  scrutinee belongs to the datatype, so the selected arm reads only fields
  its constructor has.

## Memory: one bounded arena per input, no collector

Every input of a batch runs in a fresh arena owned by its caller:

- The JIT handle owns one buffer for its lifetime. It is not an OCaml
  value and holds no OCaml values, so the OCaml collector never scans or
  moves it. A batch resets the arena before each input.
- The linked driver keeps one static buffer and resets it per input. The
  object entry gains an arena pointer and a limit:
  `int64_t agx_entry_data(int64_t n, uint8_t *arena, int64_t bytes)`.
  The existing `agx_entry_nat` keeps its signature and its behavior.
- Allocation is a bump of the arena offset with one bounds check. If the
  next cell does not fit, the run stops with a distinct code, −3, and the
  command reports an exhausted memory budget with its own exit status.
  This is resource exhaustion, not a semantic error and not an overflow.
- Nothing is freed during a run. Inputs are independent and each run's
  result is copied out before the reset, so no value outlives its arena.
  Reference counting or tracing would add a cost to every step for
  programs whose working set the arena bound already limits.

The default arena is 1 MiB per input, a power of two, adjustable within a
fixed maximum.
The existing step budget of 4,096 per input still applies, so a run cannot
spin without allocating either.

## Recursion over data

The present schedules recognize recursion on a natural. Data adds two:

1. **A tail loop over a structure,** such as `length` with an
   accumulator, descends into a field of the scrutinized cell. The loop
   state holds the field's word. Each iteration spends one step, as now.
2. **A fold over a list spine,** such as `sum (x ∷ xs) = x + sum xs`,
   cannot run bottom-up without the spine. It pushes each cell offset onto
   an explicit stack in the arena while descending, then combines the
   answers while popping. The stack counts against the arena bound, so a
   long list exhausts memory rather than the machine stack.

General recursion over trees, with several recursive fields, needs the
explicit stack for each pending call and is a later slice.

## Native code changes

The command buffer gains loads and stores at a constant offset from an
arena base and a block parameter for the base. A function stays call-free
and keeps its single loop shape. The arena base is the second argument,
which the bridge checks like the existing fuel parameter. Executable
mappings continue to forbid trap sites and relocations.

Native splits run both arms branch-free. An unselected arm may therefore
load a field through a word that is not a cell of that constructor, for
example a nullary value or an overflowed intermediate. Such a load must
stay inside the arena even though its result is discarded. The arena
size is a power of two, and the bridge masks every load and store
address to it after adding the field offset. A masked address is always
in bounds, so no load can fault or read outside the arena, and the
selected arm, whose offsets the allocator produced, reads exactly its
cell. Allocation alone checks the remaining space, because it decides
the result.

## Output

The entry keeps returning a natural or a Boolean in the first slices, so
the command output is unchanged. A data result needs a printer that walks
the arena before it is reset and writes Agda syntax, for example
`3 ∷ 1 ∷ []`, within an output budget. That printer belongs at the root
with the other output and comes in a later slice, with the result's type
supplied by the checker.

## Slices

1. Datatypes whose constructors have no fields, such as enumerations, as
   odd words with case splits. No arena.
2. The arena, allocation, field loads and tail loops over a structure,
   with naturals and Booleans as entry results.
3. Folds over a list spine with the explicit stack.
4. Printing data results.
5. Porting the input from checked HIR to the shared erased IR when it
   exists.

A record result of a primitive recursion does not follow from this design.
It needs several answer words in the fold state and the seed, which is
independent of the heap, and stays a separate increment.

## Open questions

- The JavaScript and Wasm lane should confirm the IR properties above, in
  particular left-to-right evaluation, explicit absurd arms and builtin
  naturals.
- Whether the arena size should come from the command line or from a
  pragma in the source.
- Whether a fold over a spine should reverse the list in place instead of
  keeping a stack, when the list is not used again.
