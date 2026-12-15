(** Emit a WebAssembly GC module from the lifted erased IR.

    Every value is an [anyref]: a natural is an [i31ref] of n + 2 below
    2[{^30}] - 2, a struct holding an [i64] below 2[{^63}], and otherwise a
    struct of base-2[{^32}] limbs, always in the smallest of the three; a
    Boolean is an [i31ref] of 0 or 1, a character an [i31ref] of its code point
    with bit 30 set, a float or a word a struct of one [f64] or [i64], a
    constructor or record a struct of its datatype, tag and field array, a
    closure a struct of its table slot and captured values, and an erased value
    [null]. Foreign bindings and coinductive records are refused with the
    construct named. Decisions 1341 and 1358 record the plan. *)

(** How strings are represented. Both are UTF-16, so the runtime above the five
    core string operations is shared. *)
type strings =
  | Js_strings
      (** JavaScript strings through the [wasm:js-string] builtins, with
          literals imported as constants from the module ["'"]. A host
          instantiates with
          [{ builtins: ["js-string"], importedStringConstants: "'" }], or
          supplies the same imports itself where the engine lacks the builtins. *)
  | Owned_strings
      (** [(array (mut i16))] values that no code mutates once built, for hosts
          without JavaScript, such as WASI. *)

type output = {
  bytes : string;  (** The binary module. *)
  records : (int * string array) list;
      (** The field names of each record datatype the module builds, by datatype
          id, so a host can read records back by name. The pair that
          [primStringUncons] builds has the id [-1]. *)
  strings : strings;
  uses_strings : bool;
      (** Whether the module handles strings, so it imports the builtins under
          [Js_strings] and exports [__string_length] and [__string_unit]. *)
  glue : string;
      (** An ES module for the host: [imports exports] builds the import object
          of the module's foreign bindings, and [instantiate bytes] instantiates
          the module with the string builtins or their polyfill and returns its
          exports. *)
}

val emit :
  ?strings:strings ->
  ?names:bool ->
  ?mark_cli_artifact:bool ->
  exports:(string * int) list ->
  Erase.program ->
  (output, string) result
(** Emit [program], which must be lifted; [strings] defaults to [Js_strings].
    With [names], the module carries a name section of the Agda names of its
    functions, so traps show where they happened; it is off by default and adds
    about 60% to a module's size. [mark_cli_artifact] adds the leading custom
    section used by CLI cleanup. Each export pairs a name with a definition; a
    constant is exported as a function of no arguments. The module also exports
    readers for a host: [__kind] (0 natural below 2[{^63}], 1 Boolean, 2
    constructor, 3 erased, 4 character, 5 string, 6 float, 7 word, 8 closure, 9
    natural of 2[{^63}] or more), [__nat] for kind 0, [__nat_limbs] and
    [__nat_limb] for kind 9 (base-2[{^32}] limbs, least significant first),
    [__bool], [__char], [__float], [__word], [__datatype], [__tag], [__size] and
    [__field]; with strings, [__nat_digits] gives a natural's decimal digits. *)

val has_cli_artifact_header : string -> bool
(** Recognize an emitted CLI artifact from its opening bytes. *)
