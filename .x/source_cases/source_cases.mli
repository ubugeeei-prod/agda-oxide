(** Agda sources as test cases for the processor's module tests. *)

val prelude : string
(** Imports placed after the module header of every case that is not [bare]: ℕ
    with [zero], [suc], [_+_], [_*_]; [Bool]; [_≡_] and [refl]; [List]; and an
    empty type [⊥]. *)

val check :
  ?options:string ->
  ?modules:(string * string) list ->
  ?bare:bool ->
  string ->
  (int, Check.diagnostic) result
(** Check a source. [options] precedes the module header. [modules] can be
    imported by name. With [bare] the body is checked alone, without header or
    prelude. Returns the number of definitions the source publishes. *)

val accepts :
  ?options:string ->
  ?modules:(string * string) list ->
  ?bare:bool ->
  string ->
  unit
(** Fail the test unless the source checks. *)

val rejects :
  ?options:string ->
  ?modules:(string * string) list ->
  ?bare:bool ->
  string ->
  string ->
  unit
(** Fail the test unless the source is rejected with a message that contains the
    given fragment. A rejection for another reason fails the test. *)

val definitions :
  ?options:string ->
  ?modules:(string * string) list ->
  ?bare:bool ->
  string ->
  int

val least_steps : ?limit:int -> (int -> ('a, Check.diagnostic) result) -> int
(** The least step budget, at most [limit] (100M by default), under which
    [check] reports no [Resource] failure. Every module has a budget of its own,
    so this is the largest own cost among the source and its imports. *)
