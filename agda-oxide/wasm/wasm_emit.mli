(** Emit a WebAssembly GC module from the lifted erased IR.

    This first slice covers first-order programs over builtin naturals,
    Booleans, data types and records: every value is an [anyref], a natural is a
    struct holding an [i64], a Boolean an [i31ref], a constructor a struct of
    its datatype, tag and field array, and an erased value [null]. A natural
    that leaves the range of [i64] traps, which is resource exhaustion, not a
    semantic result. Closures, strings, characters, floats, words and foreign
    bindings are refused with the construct named. Decision 1341 records the
    plan. *)

type output = {
  bytes : string;  (** The binary module. *)
  records : (int * string array) list;
      (** The field names of each record datatype the module builds, by datatype
          id, so a host can read records back by name. *)
}

val emit :
  exports:(string * int) list -> Erase.program -> (output, string) result
(** Emit [program], which must be lifted. Each export pairs a name with a
    definition; a constant is exported as a function of no arguments. The module
    also exports [__kind], [__nat], [__bool], [__datatype], [__tag], [__size]
    and [__field] to read values back: [__kind] is 0 for a natural, 1 for a
    Boolean, 2 for a constructor and 3 for an erased value. *)
