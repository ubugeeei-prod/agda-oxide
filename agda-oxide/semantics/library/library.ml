(* Sources for the builtin modules that every Agda program may import. They
   are embedded so a distributed Ag2O needs no Agda installation. *)

let bool, nat, list, maybe = Builtin_types.(bool, nat, list, maybe)
let unit, sigma, strict = Builtin_types.(unit, sigma, strict)

let equality, equality_erase, equality_rewrite, trust_me =
  Builtin_types.(equality, equality_erase, equality_rewrite, trust_me)

let coinduction, io, size = Builtin_types.(coinduction, io, size)

let char, char_properties, string, string_properties =
  Builtin_scalars.(char, char_properties, string, string_properties)

let int, word, word_properties = Builtin_scalars.(int, word, word_properties)
let float, float_properties = Builtin_scalars.(float, float_properties)

let from_nat, from_neg, from_string =
  Builtin_scalars.(from_nat, from_neg, from_string)

let primitive_cubical, cubical_path, cubical_sub =
  Builtin_cubical.(primitive_cubical, cubical_path, cubical_sub)

let cubical_hcomp_u, cubical_equiv, cubical_glue =
  Builtin_cubical.(cubical_hcomp_u, cubical_equiv, cubical_glue)

let reflection, reflection_properties, reflection_external =
  Builtin_reflection.(reflection, reflection_properties, reflection_external)

let modules =
  [
    (* Data types, equality and the operations on them. *)
    ("Agda.Builtin.Bool", bool);
    ("Agda.Builtin.Nat", nat);
    ("Agda.Builtin.List", list);
    ("Agda.Builtin.Maybe", maybe);
    ("Agda.Builtin.Unit", unit);
    ("Agda.Builtin.Sigma", sigma);
    ("Agda.Builtin.Equality", equality);
    ("Agda.Builtin.Equality.Erase", equality_erase);
    ("Agda.Builtin.Equality.Rewrite", equality_rewrite);
    ("Agda.Builtin.TrustMe", trust_me);
    ("Agda.Builtin.Strict", strict);
    ("Agda.Builtin.Coinduction", coinduction);
    ("Agda.Builtin.IO", io);
    ("Agda.Builtin.Size", size);
    (* Scalars and the injectivity of their conversions. *)
    ("Agda.Builtin.Char", char);
    ("Agda.Builtin.Char.Properties", char_properties);
    ("Agda.Builtin.String", string);
    ("Agda.Builtin.String.Properties", string_properties);
    ("Agda.Builtin.Int", int);
    ("Agda.Builtin.Word", word);
    ("Agda.Builtin.Word.Properties", word_properties);
    ("Agda.Builtin.Float", float);
    ("Agda.Builtin.Float.Properties", float_properties);
    (* Classes that overload literals. *)
    ("Agda.Builtin.FromNat", from_nat);
    ("Agda.Builtin.FromNeg", from_neg);
    ("Agda.Builtin.FromString", from_string);
    (* Paths, partial elements and gluing. *)
    ("Agda.Primitive.Cubical", primitive_cubical);
    ("Agda.Builtin.Cubical.Path", cubical_path);
    ("Agda.Builtin.Cubical.Sub", cubical_sub);
    ("Agda.Builtin.Cubical.HCompU", cubical_hcomp_u);
    ("Agda.Builtin.Cubical.Equiv", cubical_equiv);
    ("Agda.Builtin.Cubical.Glue", cubical_glue);
    (* Reflection. *)
    ("Agda.Builtin.Reflection", reflection);
    ("Agda.Builtin.Reflection.Properties", reflection_properties);
    ("Agda.Builtin.Reflection.External", reflection_external);
  ]

let find : string -> string option =
  let module StaticMap = Static_map in
  match StaticMap.build (Array.of_list modules) with
  | Ok table -> fun name -> StaticMap.find table name
  | Error _ -> fun name -> List.assoc_opt name modules

let names = List.map fst modules
