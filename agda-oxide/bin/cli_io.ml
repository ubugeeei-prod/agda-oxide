module AgdaLib = Agda_lib

type entry =
  | Missing
  | Regular_file
  | Executable_file
  | Directory
  | Other_entry

type _ input =
  | Stdin : Source.t input
  | File : string -> Source.t input
  | Import : string -> Source.t option input
  | Canonical_directory : string -> string option input
  | Directory : string -> AgdaLib.directory option input
  | Subdirectories : string -> string list input
  | Environment : string -> string option input
  | Executable : string input
  | Entry : string -> entry input

let subdirectory_limit = 256

type read_error = Input_limit | Io_error of string
type read = { read : 'a. 'a input -> limit:int -> ('a, read_error) result }

type reader = {
  read : 'a. 'a input -> limit:int -> ('a, read_error) result @@ portable;
}

let read_error_text = function
  | Input_limit -> "the file is larger than 1 MiB"
  | Io_error message -> message

let library_files ({ read } : read) : Owning_library.files =
  let text result = Result.map_error read_error_text result in
  {
    list_directory = (fun path -> text (read (Directory path) ~limit:0));
    read_library = (fun path ~limit -> text (read (File path) ~limit));
    list_subdirectories =
      (fun path -> text (read (Subdirectories path) ~limit:0));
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
type lsp = { includes : string list; use_libraries : bool; infoview : bool }
type clean_error = Clean_limit | Clean_io of string

type process = {
  program : string;
  arguments : string list;
  input : string;
  timeout : float;
  output_limit : int;
}

type process_status = Exited of int | Signaled of int | Timed_out
type process_output = { status : process_status; output : string }

type console = {
  write : stream -> string -> unit;
  flush : stream -> unit;
  stderr_is_terminal : unit -> bool;
  use_binary_streams : unit -> unit;
  serve_lsp : lsp -> int;
  link : output:string -> Lower.object_file -> (unit, string) result;
  write_files : (string * string) list -> (unit, string) result;
  clean : dry_run:bool -> (string list, clean_error) result;
  make_directories : string -> (unit, string) result;
  remove_entry : string -> (unit, string) result;
  run_process : process -> (process_output, string) result;
  exchange_lsp : process -> Json.t list -> (Json.t list, string) result;
}

type _ request =
  | Read : 'a input * int -> ('a, read_error) result request
  | Write : stream * string -> unit request
  | Flush : stream -> unit request
  | Stderr_is_terminal : bool request
  | Use_binary_streams : unit request
  | Serve_lsp : lsp -> int request
  | Link : string * Lower.object_file -> (unit, string) result request
  | Write_files : (string * string) list -> (unit, string) result request
  | Clean : bool -> (string list, clean_error) result request
  | Make_directories : string -> (unit, string) result request
  | Remove_entry : string -> (unit, string) result request
  | Run_process : process -> (process_output, string) result request
  | Exchange_lsp : process * Json.t list -> (Json.t list, string) result request

type _ Effect.t += Io : 'a request -> 'a Effect.t

(* The command driver is native-only. Keep the dynamically scoped operations
   inside this module and install their handler in [Cli.run]. *)
let perform request = (Effect.perform [@alert "-unsafe_effects"]) (Io request)
let read input ~limit = perform (Read (input, limit))
let write stream text = perform (Write (stream, text))
let flush stream = perform (Flush stream)
let stderr_is_terminal () = perform Stderr_is_terminal
let use_binary_streams () = perform Use_binary_streams
let serve_lsp options = perform (Serve_lsp options)
let link ~output object_file = perform (Link (output, object_file))
let write_files files = perform (Write_files files)
let clean ~dry_run = perform (Clean dry_run)
let make_directories path = perform (Make_directories path)
let remove_entry path = perform (Remove_entry path)
let run_process process = perform (Run_process process)
let exchange_lsp process messages = perform (Exchange_lsp (process, messages))

let suggestion_provider run (invocation : Suggest.invocation) =
  match
    run
      {
        program = invocation.program;
        arguments = invocation.arguments;
        input = invocation.input;
        timeout = invocation.timeout;
        output_limit = invocation.output_limit;
      }
  with
  | Error message -> Error message
  | Ok { status = Exited 0; output } -> Ok output
  | Ok { status = Exited code; _ } ->
      Error (Printf.sprintf "exit status %d" code)
  | Ok { status = Signaled signal; _ } ->
      Error (Printf.sprintf "stopped by signal %d" signal)
  | Ok { status = Timed_out; _ } -> Error "timed out"

let handle ~reader ~console run =
  let interpret : type a. a request -> a = function
    | Read (input, limit) -> reader.read input ~limit
    | Write (stream, text) -> console.write stream text
    | Flush stream -> console.flush stream
    | Stderr_is_terminal -> console.stderr_is_terminal ()
    | Use_binary_streams -> console.use_binary_streams ()
    | Serve_lsp options -> console.serve_lsp options
    | Link (output, object_file) -> console.link ~output object_file
    | Write_files files -> console.write_files files
    | Clean dry_run -> console.clean ~dry_run
    | Make_directories path -> console.make_directories path
    | Remove_entry path -> console.remove_entry path
    | Run_process process -> console.run_process process
    | Exchange_lsp (process, messages) -> console.exchange_lsp process messages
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
