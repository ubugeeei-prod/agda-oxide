let describe = Test.describe
let assert_eq, fail = Test.(assert_eq, fail)

let run () =
  describe "foreign pragmas" @@ fun it ->
  it "should read JavaScript pragmas and ignore other backends" (fun () ->
      match
        Erase.foreign_pragmas ~module_name:"m" ~path:"m.agda"
          (Source.of_string
             "module m where\n\
              {-# FOREIGN JS import { x } from \"y\"; #-}\n\
              {-# COMPILE GHC f = id #-}\n\
              {-# COMPILE JS f = a => a #-}\n\
              {-# COMPILE JS _>>=_ = m => k => k(m) #-}\n")
      with
      | Ok foreign ->
          assert_eq
            ~expected:[ ("m.f", "a => a"); ("m._>>=_", "m => k => k(m)") ]
            (List.map
               (fun (b : Erase.binding) -> (b.agda_name, b.code))
               foreign.bindings);
          assert_eq ~expected:[ "import { x } from \"y\";" ] foreign.blocks
      | Error message -> fail message);
  it "should read the pragmas of the backend it is asked for" (fun () ->
      match
        Erase.foreign_pragmas ~backend:"WASM" ~module_name:"m" ~path:"m.agda"
          (Source.of_string
             "module m where\n\
              {-# COMPILE JS f = a => a #-}\n\
              {-# COMPILE WASM f = identity #-}\n")
      with
      | Ok foreign ->
          assert_eq
            ~expected:[ ("m.f", "identity") ]
            (List.map
               (fun (b : Erase.binding) -> (b.agda_name, b.code))
               foreign.bindings)
      | Error message -> fail message)
