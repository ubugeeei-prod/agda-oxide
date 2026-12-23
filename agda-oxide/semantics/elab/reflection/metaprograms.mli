@@ portable

(** Check tactics, macros and unquoted declarations in the caller's session. *)

val run_tactic :
  result:(Term.closure * Term.value) option ->
  Session.state ->
  Session.ctx ->
  int ->
  Term.value ->
  Term.term ->
  Term.value ->
  unit

val unquote :
  Session.state ->
  Session.ctx ->
  int ->
  Parse.expr Mixfix.tree ->
  Term.value ->
  Term.term

val macro :
  Session.state ->
  Session.ctx ->
  int ->
  Session.entity ->
  Parse.expr Mixfix.tree list ->
  Term.value option ->
  Term.term * Term.value

val declarations :
  ?before_final_clauses:(Session.ctx -> unit) ->
  Session.state ->
  Session.ctx ->
  int ->
  Parse.unquote ->
  int list ->
  Parse.expr ->
  unit
