@@ portable

(** The warnings that agx does not decide, and the source that can raise them.

    agx reports some of Agda's warnings where Agda reports them. Under
    [--warning=error] another enabled warning could stop Agda on a module that
    agx accepts. Each such warning is raised by Agda only around certain syntax:
    a keyword, a pragma, or an attribute. A module that contains that syntax,
    and makes the warning an error, is refused. *)

val refusal :
  ?declarations:Parse.declaration list ->
  ?relevance_attributes:int list ->
  Options.t ->
  Lex.t ->
  (Warnings.name * int) option
(** The first warning in Agda's order that the options make fatal, that agx does
    not decide, and that the source could raise, with the token that could raise
    it. Supply the top-level declarations and relevance attribute positions of
    the same file to recognize checked directives and annotations. *)

val decided : Warnings.name -> bool
(** Whether agx reports the warning wherever Agda would, or Agda cannot raise it
    in a module that agx checks. Agda's errors are decided: agx rejects what
    they report. *)
