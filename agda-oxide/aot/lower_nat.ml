module Entry = Lower_entry

type t = Entry.t

type error =
  | Unsupported of string
  | Out_of_range
  | Resource_limit
  | Backend_error of string

let lower checked ~entry =
  try Ok (Entry.lower Scalar.Nat_result checked ~entry) with
  | Scalar.Refused (Scalar.Unsupported reason) -> Error (Unsupported reason)
  | Scalar.Refused Scalar.Resource_limit -> Error Resource_limit
  | Term.Resource_exhausted Term.Literal -> Error Out_of_range
  | Cranelift.Error message -> Error (Backend_error message)

let backend_error message = Backend_error message

let object_code entry =
  Entry.object_code entry |> Result.map_error backend_error

let dump entry = Entry.dump entry |> Result.map_error backend_error
