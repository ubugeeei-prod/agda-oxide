(* Sources for the builtin modules that every Agda program may import. They
   are embedded so a distributed agx needs no Agda installation. *)

let bool, nat, list, maybe = Builtin_types.(bool, nat, list, maybe)

let equality, equality_erase, trust_me, equality_rewrite =
  Builtin_types.(equality, equality_erase, trust_me, equality_rewrite)

let unit, sigma, strict = Builtin_types.(unit, sigma, strict)

let char, char_properties, string, string_properties =
  Builtin_scalars.(char, char_properties, string, string_properties)

let int, word, word_properties, literal_converter =
  Builtin_scalars.(int, word, word_properties, literal_converter)

let coinduction, io = Builtin_types.(coinduction, io)

let primitive_cubical, cubical_path =
  Builtin_cubical.(primitive_cubical, cubical_path)

let float = Builtin_scalars.float
let reflection = Builtin_reflection.reflection
let float_properties = Builtin_scalars.float_properties

let reflection_properties, reflection_external =
  Builtin_reflection.(reflection_properties, reflection_external)

let size = Builtin_types.size

let cubical_sub, cubical_hcomp_u, cubical_equiv, cubical_glue =
  Builtin_cubical.(cubical_sub, cubical_hcomp_u, cubical_equiv, cubical_glue)

let modules =
  [
    ("Agda.Builtin.Bool", bool);
    ("Agda.Primitive.Cubical", primitive_cubical);
    ("Agda.Builtin.Cubical.Path", cubical_path);
    ("Agda.Builtin.Cubical.Sub", cubical_sub);
    ("Agda.Builtin.Cubical.HCompU", cubical_hcomp_u);
    ("Agda.Builtin.Cubical.Equiv", cubical_equiv);
    ("Agda.Builtin.Cubical.Glue", cubical_glue);
    ("Agda.Builtin.Nat", nat);
    ("Agda.Builtin.List", list);
    ("Agda.Builtin.Maybe", maybe);
    ("Agda.Builtin.Equality", equality);
    ("Agda.Builtin.Equality.Erase", equality_erase);
    ("Agda.Builtin.TrustMe", trust_me);
    ("Agda.Builtin.Equality.Rewrite", equality_rewrite);
    ("Agda.Builtin.Unit", unit);
    ("Agda.Builtin.Sigma", sigma);
    ("Agda.Builtin.Strict", strict);
    ("Agda.Builtin.Char", char);
    ("Agda.Builtin.Char.Properties", char_properties);
    ("Agda.Builtin.String", string);
    ("Agda.Builtin.String.Properties", string_properties);
    ("Agda.Builtin.Int", int);
    ("Agda.Builtin.Word", word);
    ("Agda.Builtin.Word.Properties", word_properties);
    ("Agda.Builtin.Coinduction", coinduction);
    ("Agda.Builtin.IO", io);
    ("Agda.Builtin.Float", float);
    ("Agda.Builtin.Float.Properties", float_properties);
    ("Agda.Builtin.Reflection", reflection);
    ("Agda.Builtin.Reflection.Properties", reflection_properties);
    ("Agda.Builtin.Reflection.External", reflection_external);
    ("Agda.Builtin.Size", size);
    ( "Agda.Builtin.FromNat",
      literal_converter ~module_:"FromNat" ~class_:"Number" ~input_module:"Nat"
        ~field:
          "Constraint : Nat → Set a\n\
          \    fromNat : ∀ n → {{_ : Constraint n}} → A"
        ~function_:"fromNat" ~builtin:"FROMNAT" );
    ( "Agda.Builtin.FromNeg",
      literal_converter ~module_:"FromNeg" ~class_:"Negative"
        ~input_module:"Nat"
        ~field:
          "Constraint : Nat → Set a\n\
          \    fromNeg : ∀ n → {{_ : Constraint n}} → A"
        ~function_:"fromNeg" ~builtin:"FROMNEG" );
    ( "Agda.Builtin.FromString",
      literal_converter ~module_:"FromString" ~class_:"IsString"
        ~input_module:"String"
        ~field:
          "Constraint : String → Set a\n\
          \    fromString : (s : String) {{_ : Constraint s}} → A"
        ~function_:"fromString" ~builtin:"FROMSTRING" );
  ]

let find : string -> string option =
  let module StaticMap = Static_map in
  match StaticMap.build (Array.of_list modules) with
  | Ok table -> fun name -> StaticMap.find table name
  | Error _ -> fun name -> List.assoc_opt name modules

let names = List.map fst modules
