(** The erased front end of the unary compiler (decision 1354).

    It lowers the lifted erased IR of {!Erase} to the plan that {!Nat_jit}
    evaluates. Straight code, records, arena cells, self tail loops and
    primitive recursions with one seed, whose other parameters stay fixed or
    move by fixed strides, or with seeds for zero and one are lowered. Closures,
    strings, characters, floats, machine words, foreign code, lazy records and
    other recursion are refused by name; nothing is replaced by a stub. Callers
    pass {!front_end} to {!Nat_jit.prepare} or {!Nat_jit.uses_arena}. The same
    front end can feed the unary object emitter in the AOT package. *)

val front_end : Nat_jit.front_end
(** Lower a checked, explicit Nat → Nat or Nat → Bool entry. Closed unary
    definitions can supply a lambda or a partial application. Helpers are
    inlined and may take and return records and data. The checked [div-helper]
    and [mod-helper] builtins divide naturals, with at most eight runtime
    divisors. A selector such as [if_then_else_] evaluates its condition and
    both branches in the order it takes them, so an overflow in the discarded
    branch still rejects the input. At most eight tail loops and folds are
    admitted across the program, and a loop carries at most 63 words.

    A fold with one seed may return a record. Each retained word occupies one
    state slot. The result admits at most eight words and at most eight levels
    of nonempty records. Two-seed folds require a scalar result.

    A fold recurses on a natural parameter. Each other parameter must stay fixed
    or move by the same stride at every recursive call: a positive literal or
    another fixed parameter, including zero. An increase checks the distance and
    terminal sum before evaluating the seed. A decrease stops at zero even if
    the total distance exceeds a machine word. With separate zero and one seeds,
    all other parameters must stay fixed. A step using only the older result
    takes floor(n / 2) steps from the seed selected by parity. A step using only
    the recent result starts at one for positive n. Using both results requires
    both seeds for n ≥ 2. The latter two forms take max(0, n − 1) steps. Seeds
    and steps may call other loops and folds.

    Lowering charges one of 256 visits per expression and statement other than
    [Return], again at each inlined call, and exhausting them is
    [Scalar.visit_limit]. A natural literal of 2⁶² or more is
    [Scalar.out_of_range]. *)
