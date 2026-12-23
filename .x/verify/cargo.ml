exception Invalid of string

let refuse message = raise (Invalid message)

let member value name =
  match Json.member value name with
  | Some value -> value
  | None -> refuse ("missing Cargo metadata field: " ^ name)

let string = function
  | Json.String text -> text
  | _ -> refuse "expected a Cargo metadata string"

let array = function
  | Json.Array entries -> entries
  | _ -> refuse "expected a Cargo metadata array"

let text value name = string (member value name)
let registry = "registry+https://github.com/rust-lang/crates.io-index"

let line_endings source =
  let buffer = Buffer.create (String.length source) in
  String.iteri
    (fun index byte ->
      if
        byte <> '\r'
        || index + 1 = String.length source
        || source.[index + 1] <> '\n'
      then Buffer.add_char buffer byte)
    source;
  Buffer.contents buffer

let direct_crates =
  [
    "cranelift-codegen";
    "cranelift-frontend";
    "cranelift-module";
    "cranelift-native";
    "cranelift-object";
  ]

let check_direct root =
  if text root "name" <> "agx-cranelift" || text root "license" <> "MIT" then
    refuse "unrecognized Cargo workspace root";
  let dependencies = array (member root "dependencies") in
  let names = List.map (fun entry -> text entry "name") dependencies in
  if List.sort String.compare names <> List.sort String.compare direct_crates
  then
    refuse "only the five reviewed Cranelift crates may be direct dependencies";
  List.iter
    (fun dependency ->
      if
        text dependency "req" <> "=0.134.0"
        || text dependency "source" <> registry
      then refuse ("unreviewed Cranelift dependency: " ^ text dependency "name"))
    dependencies

let mit_licenses =
  [
    "MIT";
    "MIT OR Apache-2.0";
    "Apache-2.0 OR MIT";
    "MIT/Apache-2.0";
    "Apache-2.0 / MIT";
    "BSD-2-Clause OR MIT OR Apache-2.0";
    "Unlicense OR MIT";
    "(MIT OR Apache-2.0) AND Unicode-3.0";
  ]

let llvm_license = "Apache-2.0 WITH LLVM-exception"

(* These published Wasmtime crates omit their common license file. The
   inspected license is retained from the pinned codegen package, not invented
   from an SPDX identifier. Adding another exception requires review. *)
let shared_license =
  [
    ("cranelift-assembler-x64", "0.134.4");
    ("cranelift-assembler-x64-meta", "0.134.4");
    ("cranelift-bitset", "0.134.0");
    ("cranelift-isle", "0.134.0");
    ("cranelift-srcgen", "0.134.4");
    ("wasmtime-internal-core", "47.0.0");
  ]

let check_package ~read ~files ~notices ~shared package =
  let name = text package "name" in
  let version = text package "version" in
  let license = text package "license" in
  if
    not
      (List.mem license mit_licenses
      || license = llvm_license || license = "Zlib")
  then
    refuse
      ("license review required: " ^ name ^ " " ^ version ^ " (" ^ license ^ ")");
  let row = Printf.sprintf "| %s | %s | %s |" name version license in
  if not (Scan.contains notices row) then
    refuse ("missing dependency inventory: " ^ name ^ " " ^ version);
  let directory = Filename.dirname (text package "manifest_path") in
  let entries = files directory |> List.sort String.compare in
  let find filename =
    List.find_opt (fun entry -> String.lowercase_ascii entry = filename) entries
  in
  let primary =
    if List.mem license mit_licenses then
      match find "license-mit" with
      | Some _ as entry -> entry
      | None -> find "license"
    else find "license"
  in
  let primary =
    match primary with Some _ -> primary | None -> find "license.txt"
  in
  let grants =
    match primary with
    | Some path -> [ read (Filename.concat directory path) ]
    | None
      when license = llvm_license && List.mem (name, version) shared_license ->
        [ shared () ]
    | None -> refuse ("missing source license: " ^ name)
  in
  let grants =
    if license = "(MIT OR Apache-2.0) AND Unicode-3.0" then
      match find "license-unicode" with
      | Some path -> read (Filename.concat directory path) :: grants
      | None -> refuse ("missing Unicode license: " ^ name)
    else grants
  in
  let additional =
    List.filter
      (fun entry ->
        String.starts_with ~prefix:"notice" (String.lowercase_ascii entry))
      entries
    |> List.map (fun path -> read (Filename.concat directory path))
  in
  List.iter
    (fun grant ->
      let grant = line_endings grant |> String.trim in
      if grant = "" || not (Scan.contains notices grant) then
        refuse
          ("missing retained license or notice text: " ^ name ^ " " ^ version))
    (grants @ additional)

let check ~read ~files ~metadata ~notices =
  try
    let packages =
      Json.parse ~max_bytes:8_388_608 metadata |> fun value ->
      array (member value "packages")
    in
    let roots, third_party =
      List.partition
        (fun entry ->
          match member entry "source" with Json.Null -> true | _ -> false)
        packages
    in
    (match roots with
    | [ root ] -> check_direct root
    | _ -> refuse "expected one owned Cargo root");
    if third_party = [] then refuse "Cargo dependency graph is empty";
    let notices = line_endings notices in
    let shared () =
      match
        List.find_opt
          (fun entry ->
            text entry "name" = "cranelift-codegen"
            && text entry "version" = "0.134.0")
          third_party
      with
      | None -> refuse "missing pinned codegen license source"
      | Some entry ->
          read
            (Filename.concat
               (Filename.dirname (text entry "manifest_path"))
               "LICENSE")
    in
    List.iter
      (fun package ->
        if text package "source" <> registry then
          refuse "unreviewed Cargo package source";
        check_package ~read ~files ~notices ~shared package)
      third_party;
    Ok (List.length third_party)
  with
  | Invalid message | Sys_error message -> Error message
  | Json.Error error -> Error ("invalid Cargo metadata: " ^ error.message)
  | Json.Resource_exhausted -> Error "Cargo metadata resource limit exceeded"
  | Json.Duplicate_member name ->
      Error ("duplicate Cargo metadata field: " ^ name)
