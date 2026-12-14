type t = Boolean of Lower_bool.t | Natural of Lower_nat.t
type result_kind = Bool_result | Nat_result | Nat_function | Bool_function
type object_file = { bytes : string; result_kind : result_kind; arena : int }

type error = Scalar.error =
  | Unsupported_entry of string
  | Limit of string
  | Backend_error of string

(* Both lowerings report an exhausted visit budget alike. *)
let visit_limit = Scalar.visit_limit

let bool_error = function
  | Lower_bool.Unsupported reason -> Unsupported_entry reason
  | Lower_bool.Resource_limit -> visit_limit
  | Lower_bool.Backend_error message -> Backend_error message

let nat_error = function
  | Lower_nat.Unsupported reason -> Unsupported_entry reason
  | Lower_nat.Out_of_range -> Scalar.out_of_range
  | Lower_nat.Resource_limit -> visit_limit
  | Lower_nat.Backend_error message -> Backend_error message

let lower checked ~entry =
  match Scalar.kind checked ~entry with
  | Error _ as failure -> failure
  | Ok Scalar.Bool_result ->
      Lower_bool.lower checked ~entry
      |> Result.map (fun p -> Boolean p)
      |> Result.map_error bool_error
  | Ok Scalar.Nat_result ->
      Lower_nat.lower checked ~entry
      |> Result.map (fun p -> Natural p)
      |> Result.map_error nat_error

(* Apply the matching operation of the lowering that admitted the program. *)
let backend ~bool ~nat = function
  | Boolean program -> bool program |> Result.map_error bool_error
  | Natural program -> nat program |> Result.map_error nat_error

let dump = backend ~bool:Lower_bool.dump ~nat:Lower_nat.dump

let object_code ~max_bytes program =
  match
    backend ~bool:Lower_bool.object_code ~nat:Lower_nat.object_code program
  with
  | Ok bytes when String.length bytes > max_bytes ->
      Error (Limit "native object byte budget exhausted")
  | result -> result

let object_file ~max_bytes program =
  let result_kind =
    match program with Boolean _ -> Bool_result | Natural _ -> Nat_result
  in
  Result.map
    (fun bytes -> { bytes; result_kind; arena = 0 })
    (object_code ~max_bytes program)
