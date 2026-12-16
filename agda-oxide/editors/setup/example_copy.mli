(** Plan [ag2o editor examples DIR]: copy the interactive proving examples
    bundled in the executable into a directory, as a workspace to open in an
    editor. Planning reads through a callback and never writes. *)

val modules : (string * string) list -> (string * string) list
(** The example modules among the bundled files, by file name, in path order:
    the [.agda] files directly below [examples/]. *)

type plan = {
  changes : Setup_plan.change list;  (** One write per new or changed module. *)
  unchanged : string list;  (** Modules already present with the same bytes. *)
  problems : string list;
      (** Modules that exist with other bytes. Without [force] the plan changes
          nothing while there is one. *)
}

val plan :
  destination:string ->
  force:bool ->
  Setup_plan.files ->
  (string * string) list ->
  plan
(** Write each module of [modules bundled] to [destination]. With [force], an
    edited copy is replaced after a backup. *)
