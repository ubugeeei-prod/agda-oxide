val check : file:string -> path:string -> string -> unit
(** Compare the bytes with the expected file, including its final newline.
    [file] is the readable test dependency. [path] is the canonical
    slash-separated repository-relative [.snap] filename, limited to 64
    components and 4096 bytes.

    A missing or unequal baseline raises [Failure]. When [AGX_SNAP_DIR] has a
    nonempty value, a mismatch first stages a proposal in that directory. Each
    snapshot is limited to 1 MiB. Invalid logical paths raise
    [Invalid_argument]. *)

(** {1 Staged proposals} *)

val store : root:string -> string
(** The directory that holds staged proposals: [AGX_SNAP_DIR] when it is set and
    nonempty, else [root/.tools/snap]. A relative [AGX_SNAP_DIR] names a
    directory below [root]. [./x snap test] stages into this directory and the
    [./x snap] commands read it. *)

type proposal = { before : string option; after : string }
(** The baseline at comparison time and the proposed bytes. [None] represents a
    missing baseline. *)

val pending : directory:string -> string list
(** List staged snapshot paths in lexicographic order. A missing store is empty.
    The scan visits at most 16,384 entries and does not follow symlinks. *)

val read : directory:string -> path:string -> proposal option
(** Read the proposal for [path]. Invalid or oversized records raise [Failure]. *)

val accept : directory:string -> root:string -> path:string -> unit
(** Publish staged bytes at [root/path] and remove the proposal. Check the
    current baseline immediately before publication and raise [Failure] if it
    has changed. Destination and store paths must have real directory ancestors.
    Serialize edits to the same path with acceptance. *)

val discard : directory:string -> path:string -> unit
(** Remove only the staged proposal for [path], if present. *)
