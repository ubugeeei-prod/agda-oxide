type t = Lower_entry.t

type error =
  | Unsupported of string
  | Out_of_range
  | Resource_limit
  | Backend_error of string

let lower checked ~entry =
  try Ok (Lower_entry.lower Scalar.Nat_result checked ~entry) with
  | Scalar.Refused (Scalar.Unsupported reason) -> Error (Unsupported reason)
  | Scalar.Refused Scalar.Resource_limit -> Error Resource_limit
  | Term.Resource_exhausted Term.Literal -> Error Out_of_range
  | Cranelift.Error message -> Error (Backend_error message)

let backend_error message = Backend_error message

let object_code entry =
  Lower_entry.object_code entry |> Result.map_error backend_error

let dump entry = Lower_entry.dump entry |> Result.map_error backend_error
