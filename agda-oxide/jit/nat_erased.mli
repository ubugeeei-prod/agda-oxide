(** The erased front end of the unary compiler (decision 1354).

    It lowers the lifted erased IR of {!Erase} to the plan that {!Nat_jit}
    evaluates and emits. Straight code, records, arena cells, self tail loops
    and primitive recursions with one seed, whose other parameters stay fixed or
    move by fixed strides, or with seeds for zero and one are lowered. Closures,
    strings, characters, floats, machine words, foreign code, lazy records and
    other recursion are refused by name; nothing is replaced by a stub. The
    command line uses it by default. A library caller selects it by passing
    {!front_end} to {!Nat_jit.prepare}, {!Nat_jit.object_code}, {!Nat_jit.dump}
    or {!Nat_jit.uses_arena}. *)

val front_end : Nat_jit.front_end
(** Lower a checked, explicit Nat → Nat or Nat → Bool entry. Its refusals and
    lowering limits start with ["erased front end: "]. A natural literal of 2⁶²
    or more is [Scalar.out_of_range], as in the HIR front end. Lowering charges
    one of 256 visits per expression and statement, again at each inlined call,
    and admits at most eight tail loop calls and eight runtime divisions. *)
