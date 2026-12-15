module AgdaLib = Agda_lib

type _ input =
  | Stdin : Source.t input
  | File : string -> Source.t input
  | Import : string -> Source.t option input
  | Canonical_directory : string -> string option input
  | Directory : string -> AgdaLib.directory option input
  | Subdirectories : string -> string list input

let subdirectory_limit = 256

type read_error = Input_limit | Io_error of string

type reader = {
  read : 'a. 'a input -> limit:int -> ('a, read_error) result @@ portable;
}

(* Backend exceptions must be raised at the performing call, where the
   workflow can classify them. *)
let resume k action =
  match action () with
  | value -> Effect.Deep.continue k value
  | exception error ->
      Effect.Deep.discontinue_with_backtrace k error
        (Printexc.get_raw_backtrace ())

type stream = Stdout | Stderr
type clean_error = Clean_limit | Clean_io of string

type console = {
  write : stream -> string -> unit;
  flush : stream -> unit;
  stderr_is_terminal : unit -> bool;
  use_binary_streams : unit -> unit;
  serve_lsp : string list -> int;
  link : output:string -> Lower.object_file -> (unit, string) result;
  write_files : (string * string) list -> (unit, string) result;
  clean : dry_run:bool -> (string list, clean_error) result;
}

type _ request =
  | Read : 'a input * int -> ('a, read_error) result request
  | Write : stream * string -> unit request
  | Flush : stream -> unit request
  | Stderr_is_terminal : bool request
  | Use_binary_streams : unit request
  | Serve_lsp : string list -> int request
  | Link : string * Lower.object_file -> (unit, string) result request
  | Write_files : (string * string) list -> (unit, string) result request
  | Clean : bool -> (string list, clean_error) result request

type _ Effect.t += Io : 'a request -> 'a Effect.t

(* The command driver is native-only. Keep the dynamically scoped operations
   inside this module and install their handler in [Cli.run]. *)
let perform request = (Effect.perform [@alert "-unsafe_effects"]) (Io request)
let read input ~limit = perform (Read (input, limit))
let write stream text = perform (Write (stream, text))
let flush stream = perform (Flush stream)
let stderr_is_terminal () = perform Stderr_is_terminal
let use_binary_streams () = perform Use_binary_streams
let serve_lsp includes = perform (Serve_lsp includes)
let link ~output object_file = perform (Link (output, object_file))
let write_files files = perform (Write_files files)
let clean ~dry_run = perform (Clean dry_run)

let handle ~reader ~console run =
  let interpret : type a. a request -> a = function
    | Read (input, limit) -> reader.read input ~limit
    | Write (stream, text) -> console.write stream text
    | Flush stream -> console.flush stream
    | Stderr_is_terminal -> console.stderr_is_terminal ()
    | Use_binary_streams -> console.use_binary_streams ()
    | Serve_lsp includes -> console.serve_lsp includes
    | Link (output, object_file) -> console.link ~output object_file
    | Write_files files -> console.write_files files
    | Clean dry_run -> console.clean ~dry_run
  in
  Effect.Deep.try_with run ()
    {
      effc =
        (fun (type a) (effect_ : a Effect.t) ->
          match effect_ with
          | Io request ->
              Some
                (fun (k : (a, _) Effect.Deep.continuation) ->
                  resume k (fun () -> interpret request))
          | _ -> None);
    }
