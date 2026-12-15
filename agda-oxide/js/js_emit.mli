(** Print a lowered program as an ES module and its TypeScript declarations.

    The output depends only on the program: names come from the qualified Agda
    names and definitions keep arena order, so the same checked source always
    gives the same bytes. *)

type output = { javascript : string; declarations : string }

val emit : ?inline:bool -> module_name:string -> Erase.program -> output
(** A self-contained ES module that inlines its runtime, and the [.d.ts] that
    describes its exports. Unless [inline] is false, a lifted definition that
    one closure or call uses is written back in place as an arrow function, so
    lifted and unlifted programs give modules of the same size. *)

val generated_header : module_name:string -> string
(** The leading comment shared by generated JavaScript and declarations. *)

val expression : Erase.expr -> string
(** A standalone JavaScript expression for a value that calls no definition.
    Nullary constructors are written as object literals. *)

val export_names : Erase.program -> (string * string) list
(** The JavaScript name of each export, paired with its Agda name. *)

val mangle : string -> string
(** A JavaScript identifier for an Agda name. ASCII letters, digits and [_] are
    kept, as are letters beyond ASCII, [-] becomes [_], [.] becomes [$], and
    other code points become their hexadecimal value between [$] signs. A
    reserved word gains a trailing [$]. Callers make the result unique. *)
