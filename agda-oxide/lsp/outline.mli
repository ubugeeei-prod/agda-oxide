(** The flat outline of a document. *)

val symbols : Workspace.document -> Json.t
(** One symbol per declared name, in source order: functions and postulates,
    datatypes and their constructors, records with their constructors and
    fields, and modules with their contents. At most 1024 symbols and 1 MiB of
    names; past either, the request fails with [-32001]. A document that does
    not parse has no symbols. *)
