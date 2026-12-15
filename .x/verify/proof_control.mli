(** Single-clause changes to safe specifications shared by the Agda oracle and
    native checks. *)

type site

type t = private {
  title : string;
  file : string;
  before : string;
  after : string;
  site : site;
  reason : string;
  code : string;
}

val cases : t list
(** Each control names its source, the expected agx diagnostic fragment [reason]
    and the first Agda error [code]. *)

val files : string list
(** The distinct unmodified specifications, relative to the elaboration
    directory. *)

val siblings : string -> string list
(** Local proof paths required by a control, including transitive imports. Keep
    the corresponding sandbox inputs in the proof_controls_test stanza. *)

val apply : t -> string -> (string * int, string) result
(** [apply case text] returns the edited source and the one-based line of the
    expected agx error. Each edited or referenced clause must be unique. *)
