module Emit = Unary_emit
module NatJit = Nat_jit

let artifact plain arena_finish message result ~front_end
    ?(arena = NatJit.default_arena) ~max_bytes checked ~entry =
  if not (NatJit.valid_arena arena) then
    Error (Scalar.Limit "expected a power-of-two arena from 16 bytes to 1 GiB")
  else
    match (front_end : NatJit.front_end) checked ~entry with
    | Error _ as error -> error
    | Ok plan -> (
        try
          let finish builder ~entry =
            if plan.heap then arena_finish builder ~entry ~bytes:arena
            else plain builder ~entry
          in
          let bytes = Emit.emit ~arena finish plan in
          if String.length bytes > max_bytes then Error (Scalar.Limit message)
          else Ok (result ~arena:(if plan.heap then arena else 0) bytes)
        with
        | Scalar.Refused (Scalar.Unsupported reason) ->
            Error (Scalar.Unsupported_entry reason)
        | Scalar.Refused Scalar.Resource_limit -> Error Scalar.visit_limit
        | Term.Resource_exhausted Term.Literal -> Error Scalar.out_of_range
        | Cranelift.Error reason -> Error (Scalar.Backend_error reason))

type object_file = { bytes : string; arena : int }

let object_artifact result =
  artifact Cranelift.unary_object Cranelift.arena_object
    "native object byte budget exhausted" result

let object_file = object_artifact (fun ~arena bytes -> { bytes; arena })
let bytes_only ~arena:_ bytes = bytes
let object_code = object_artifact bytes_only

let dump =
  artifact Cranelift.unary_dump Cranelift.arena_dump
    "CLIF dump byte budget exhausted" bytes_only
