(** One language server session shared by the editor and infoview pages. The
    editor's messages reach the session as before; pages may ask the session's
    [ag2o/] requests, a fixed set of navigation requests, and its advertised
    commands, under ids the bridge assigns so that every answer returns to the
    page that asked. The bridge follows the editor's cursor ({!Cursor}) and
    tells the pages, and answers the page's own [infoview/] requests. It also
    serves the command [ag2o.openInfoview], which starts the loopback server and
    opens the page in the editor's browser.

    The bridge performs no I/O: the executable root feeds it inputs and carries
    out its outputs. *)

type client = int
(** A page, by the number the root gave its event stream. *)

type input =
  | Editor of string  (** One JSON body the editor sent. *)
  | Page of client * string  (** One JSON body a page posted. *)
  | Opened of client  (** A page opened its event stream. *)
  | Closed of client  (** A page's event stream ended. *)

type output =
  | To_editor of string  (** One JSON body for the editor. *)
  | To_page of client * string  (** One JSON message for a page's stream. *)
  | Listen
      (** Start the loopback server, then report its address with [listening].
          Requested at most once. *)
  | Exit of int  (** The session exited with this status. *)

type t

val create : ?open_on_start:bool -> Lsp.t -> t
(** A bridge over a session. With [open_on_start], the bridge requests the
    loopback server once the editor is initialized and opens the page. *)

val step :
  ?files:Lsp.files @ local ->
  ?provider:Suggest.provider @ local ->
  ?defer:bool ->
  t ->
  input ->
  output list
(** Handle one input. Outputs keep the session's order. [defer] is as for
    [Lsp.handle], for an editor message. *)

val listening : t -> url:string -> output list
(** The loopback server listens at [url]: answer waiting [ag2o.openInfoview]
    commands and open the page in the editor. *)

val open_command : string
(** ["ag2o.openInfoview"]. *)

val max_pending : int
(** The most page requests the session may owe answers to at once. *)
