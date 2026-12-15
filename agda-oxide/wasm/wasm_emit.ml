let unsigned, byte = Builder.(unsigned, byte)
let units_type, fields_type = Builder.(units_type, fields_type)
let closure_type = Builder.closure_type
let reserve, define, export = Builder.(reserve, define, export)
let i32_const = Builder.i32_const
let local_get = Builder.local_get
let call, cast = Builder.(call, cast)
let end_ = Builder.end_
let new_fn = Builder.new_fn
let finish = Builder.finish

type strings = Builder.strings = Js_strings | Owned_strings

type output = {
  bytes : string;
  records : (int * string array) list;
  strings : strings;
  uses_strings : bool;
  glue : string;
}

let has_cli_artifact_header = Builder.has_cli_artifact_header

let definition ctx (d : Erase.definition) =
  let params = List.map (fun _ -> Builder.Any) d.parameters in
  let f = new_fn params in
  let parameters =
    List.mapi
      (fun n index ->
        Hashtbl.replace f.ir index n;
        n)
      d.parameters
  in
  let b = f.code in
  if d.loops then (
    Builder.loop b;
    Lower.stmt ctx f ~parameters ~depth:0 d.body;
    end_ b)
  else Lower.stmt ctx f ~parameters ~depth:0 d.body;
  Builder.unreachable b;
  finish f

(* A constant is computed once: its cache holds a one-element array after
   the first call, since the value itself may be [null]. *)
let cached ~global ~init =
  let f = new_fn [] in
  let b = f.code in
  let result = Builder.local f Builder.Any in
  Builder.global_get b global;
  byte b 0xd1 (* ref.is_null *);
  Builder.i32_eqz b;
  Builder.if_ b None;
  Builder.global_get b global;
  i32_const b 0;
  Builder.array_get b fields_type;
  Builder.return_ b;
  end_ b;
  call b init;
  Builder.local_tee b result;
  Builder.array_new_fixed b fields_type 1;
  Builder.global_set b global;
  local_get b result;
  finish f

let emit ?(strings = Js_strings) ?(names = false) ?(mark_cli_artifact = false)
    ~exports program =
  try
    let definitions = Erase.definitions program in
    let found = Assembly.scan definitions in
    let m : Builder.module_ =
      {
        strings;
        signatures = Hashtbl.create 32;
        signature_list = [];
        imports = [];
        imported_functions = 0;
        imported_globals = 0;
        bodies = Hashtbl.create 64;
        function_count = 0;
        globals = [];
        global_count = 0;
        data = [];
        data_count = 0;
        start = Buffer.create 64;
        helpers = Hashtbl.create 32;
        named_globals = Hashtbl.create 16;
        exports = [];
        elements = [];
        names = Hashtbl.create 64;
        element_count = 0;
        apply = 0;
      }
    in
    let ctx : Operands.context =
      {
        m;
        indices = Hashtbl.create 64;
        slots = found.slots;
        literals = Hashtbl.create 16;
        records = Hashtbl.create 8;
        foreign = Hashtbl.create 8;
        definitions = Hashtbl.create 64;
        folds = Hashtbl.create 8;
        apply = 0;
      }
    in
    List.iter
      (fun (d : Erase.definition) -> Hashtbl.replace ctx.definitions d.id d)
      definitions;
    let texts = List.rev found.text_order in
    (* Imports come first in their index spaces. *)
    (match strings with
    | Js_strings when found.uses_strings ->
        Strings.import_builtins m;
        List.iter
          (fun text ->
            Hashtbl.replace ctx.literals text
              (Builder.import_global m ~module_name:"'" ~field:text
                 Builder.Ref_extern))
          texts
    | _ -> ());
    (* Host functions of the foreign bindings, imported from [ffi]. *)
    let host =
      List.mapi
        (fun position code ->
          let key = string_of_int position in
          let binding, entry =
            match Foreign.parse_binding code with
            | `Identity -> (Foreign.Identity, None)
            | `Pure -> (Foreign.Pure, None)
            | `Bind -> (Foreign.Bind, None)
            | `Erased -> (Foreign.Erased_binding, None)
            | `Ref_new -> (Foreign.Ref_new, None)
            | `Ref_get -> (Foreign.Ref_get, None)
            | `Ref_set -> (Foreign.Ref_set, None)
            | `Host (action, params, result, js) ->
                let parameter_types, result_types =
                  Foreign.host_signature params result
                in
                let import =
                  Builder.import_function m ~module_name:"ffi" ~field:key
                    parameter_types result_types
                in
                ( Foreign.Host { action; params; result; code = js; import },
                  Some (key, params, js) )
          in
          Hashtbl.replace ctx.foreign code (key, binding);
          entry)
        (List.rev found.foreign_order)
      |> List.filter_map Fun.id
    in
    (match strings with
    | Owned_strings ->
        List.iter
          (fun text ->
            let units = Assembly.utf16 text in
            let global =
              Builder.global m (Builder.Ref_null units_type) (fun b ->
                  Builder.ref_null b units_type)
            in
            let segment = Builder.passive m units in
            i32_const m.start 0;
            i32_const m.start (String.length units / 2);
            Builder.gc m.start 0x09 (* array.new_data *);
            unsigned m.start units_type;
            unsigned m.start segment;
            Builder.global_set m.start global;
            Hashtbl.replace ctx.literals text global)
          texts
    | Js_strings -> ());
    (* Functions: [apply], one trampoline per closure target, the
       definitions, the constants' caches, then the runtime as it is asked
       for. *)
    let closures = List.rev found.closures in
    ctx.apply <- reserve m [ Builder.Any; Builder.Any ] [ Builder.Any ];
    m.apply <- ctx.apply;
    (* Closure targets take the first slots, in the order [scan] numbered
       them; the runtime's slot functions follow. *)
    let trampolines =
      List.map
        (fun id ->
          let index = reserve m [ Builder.Any; Builder.Any ] [ Builder.Any ] in
          ignore (Builder.add_slot m index);
          (id, index))
        closures
    in
    let constants =
      List.filter (fun (d : Erase.definition) -> d.parameters = []) definitions
    in
    let indices =
      List.map
        (fun (d : Erase.definition) ->
          let index =
            reserve m
              (List.map (fun _ -> Builder.Any) d.parameters)
              [ Builder.Any ]
          in
          Hashtbl.replace ctx.indices d.id index;
          Hashtbl.replace m.names index d.agda_name;
          (d, index))
        definitions
    in
    let initializers =
      List.map
        (fun (d : Erase.definition) ->
          let global =
            Builder.global m (Builder.Ref_null fields_type) (fun b ->
                Builder.ref_null b fields_type)
          in
          (d, global, reserve m [] [ Builder.Any ]))
        constants
    in
    (* A constant's function reads the cache; its initializer computes the
       value. *)
    List.iter
      (fun ((d : Erase.definition), index) ->
        match
          List.find_opt
            (fun ((c : Erase.definition), _, _) -> c.id = d.id)
            initializers
        with
        | Some (_, global, init) ->
            define m index (cached ~global ~init);
            define m init (definition ctx d)
        | None -> define m index (definition ctx d))
      indices;
    (* [apply closure argument] calls the closure's trampoline with its
       captured values and the argument. *)
    (let f = new_fn [ Builder.Any; Builder.Any ] in
     let b = f.code in
     (* An erased value, such as a proof applied to an argument, applies
        to itself, as the JavaScript sentinel does. *)
     local_get b 0;
     byte b 0xd1 (* ref.is_null *);
     Builder.if_ b None;
     Builder.ref_null_any b;
     Builder.return_ b;
     end_ b;
     local_get b 0;
     cast b closure_type;
     Builder.struct_get b closure_type 1;
     local_get b 1;
     local_get b 0;
     cast b closure_type;
     Builder.struct_get b closure_type 0;
     byte b 0x11 (* call_indirect *);
     unsigned b
       (Builder.signature m [ Builder.Any; Builder.Any ] [ Builder.Any ]);
     unsigned b 0;
     define m ctx.apply (finish f));
    (* A trampoline unpacks the captured values and calls the target. *)
    List.iter
      (fun (id, index) ->
        let d =
          List.find (fun (d : Erase.definition) -> d.id = id) definitions
        in
        let captured = List.length d.parameters - 1 in
        if captured < 0 then Builder.refuse "a closure of a constant";
        let f = new_fn [ Builder.Any; Builder.Any ] in
        let b = f.code in
        for i = 0 to captured - 1 do
          local_get b 0;
          cast b fields_type;
          i32_const b i;
          Builder.array_get b fields_type
        done;
        local_get b 1;
        call b (Hashtbl.find ctx.indices id);
        define m index (finish f))
      trampolines;
    Readers.readers m ~strings:found.uses_strings;
    export m "__apply" 0x00 ctx.apply;
    export m "__run" 0x00
      (Builder.helper m "run" [ Builder.Any ] [ Builder.Any ] (fun _ b ->
           local_get b 0;
           Builder.ref_null_any b;
           call b ctx.apply));
    if found.uses_strings && strings = Js_strings then
      export m "__unit_at" 0x00
        (Builder.helper m "unit at" [ Builder.Any; Builder.I32 ] [ Builder.I32 ]
           (fun _ b ->
             local_get b 0;
             cast b units_type;
             local_get b 1;
             Builder.array_get_u b units_type));
    List.iter
      (fun (exported, id) ->
        export m exported 0x00 (Operands.function_index ctx id))
      exports;
    let start =
      if Buffer.length m.start = 0 then None
      else
        let index = reserve m [] [] in
        let f = new_fn [] in
        Buffer.add_buffer f.code m.start;
        define m index (finish f);
        Some index
    in
    let bytes =
      Assembly.encode m ~names ~mark_cli_artifact ~table_size:m.element_count
        ~elements:(List.rev m.elements) ~start
    in
    Ok
      {
        bytes;
        records =
          Hashtbl.fold (fun id names acc -> (id, names) :: acc) ctx.records []
          |> List.sort compare;
        strings;
        uses_strings = found.uses_strings;
        glue = Foreign.glue host;
      }
  with Builder.Refuse message -> Error message
