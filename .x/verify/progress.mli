(** The phases of a verification run as status lines on a terminal or in a log.

    A phase begins with [start], follows its work through [update] or the output
    given to [feed], and ends with [finish] or [fail]. Rich output keeps one
    bounded activity line with the phase name and live counts. Compact output
    writes phase summaries. Color marks phase status. *)

type mode = Rich | Compact
type color = Auto | Always | Never
type t

val color_enabled :
  color -> interactive:bool -> no_color:bool -> term:string option -> bool
(** Whether to color the output. [Auto] colors an interactive terminal unless
    [no_color] holds or [term] is [Some "dumb"]. *)

val create :
  ?clock:(unit -> float) ->
  mode:mode ->
  interactive:bool ->
  color:bool ->
  write:(string -> unit) ->
  unit ->
  t
(** Report through [write]. [clock] defaults to the wall clock. *)

val start :
  ?announce:bool -> ?persistent:bool -> ?since:float -> t -> string -> unit
(** Begin a phase. [since] dates work that began earlier on the same clock, such
    as a build that ran concurrently with previous phases. [persistent] keeps
    the heading above the activity line. *)

val update : t -> completed:int -> total:int -> string -> unit
(** Show the count of completed items and the name of the latest one. *)

val feed : t -> Exec.stream -> string -> unit
(** Accept arbitrary output chunks. Complete lines are formatted once; raw
    process capture remains the caller's responsibility. *)

val native_tick : t -> unit
(** Refresh elapsed time and the latest native test counts at the display's
    cadence, including while the build is silent. *)

val finish : ?detail:string -> ?empty_detail:string -> t -> unit
(** End the phase with its elapsed time and [detail], by default the groups and
    tests that the fed output reported as passed. [empty_detail] covers a
    successful phase with no counts to display. *)

val fail : t -> unit
(** End the phase as failed. *)

val count_cases : string -> int
(** Sum the [N named cases passed] suffixes in the complete native log for the
    verification report. Raw lines need no group label and have no display
    length limit. *)

val failure_excerpt : limit:int -> stdout:string -> stderr:string -> string
(** Prefer the first diagnostic. Include its compiler location when the location
    and first error line fit in [limit] bytes. The caller retains both complete
    streams. *)
