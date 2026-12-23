let accepts, rejects = Source_cases.(accepts, rejects)
let nat, equality = Pragmas_builtin_sources_test.(nat, equality)

let register it =
  it "should bind an integer type alias without assigning constructor roles"
    (fun () ->
      let source definition =
        nat
        ^ {|
data Sum (A B : Set) : Set where
  left : A → Sum A B
  right : B → Sum A B
data U : Set where
  u : U
|}
        ^ definition ^ "\n{-# BUILTIN INTEGER I #-}\n"
      in
      let alias = source "I = Sum N (Sum U N)" in
      accepts ~bare:true alias;
      List.iter
        (fun definition ->
          rejects ~bare:true (source definition) "expected a datatype")
        [
          "I = U";
          "I = N → N";
          "I = Set";
          "I : Set → Set\nI A = Sum A A";
          "abstract\n  I : Set\n  I = Sum N (Sum U N)";
          "postulate I : Set";
        ];
      rejects ~bare:true (source "I = Sum N _") "unsolved metavariable";
      rejects ~bare:true
        (alias ^ "{-# BUILTIN INTEGER I #-}\n")
        "duplicate binding for builtin INTEGER";
      rejects ~bare:true
        (alias ^ "{-# BUILTIN INTEGERNEGSUC s #-}\n")
        "INTEGERNEGSUC needs a constructor of INTEGER");
  it "should reject malformed integer and equality representations" (fun () ->
      let integer = "data I : Set where\n  pos neg : N → I\n" in
      let bind = "{-# BUILTIN INTEGER I #-}\n" in
      rejects ~bare:true
        ("data I : Set where\n  none : I\n" ^ bind)
        "INTEGER needs the NATURAL builtin";
      List.iter
        (fun definition ->
          rejects ~bare:true
            (nat ^ definition ^ bind)
            "INTEGER needs two constructors from NATURAL")
        [
          "data I (A : Set) : Set where\n  pos neg : N → I A\n";
          "data I : N → Set where\n  pos neg : (n : N) → I n\n";
          "record I : Set where\n  constructor mk\n  field n : N\n";
          "data I : Set where\n  pos : N → I\n";
          "data I : Set where\n  pos : I\n  neg : N → I\n";
        ];
      rejects ~bare:true
        (nat ^ integer ^ bind ^ "{-# BUILTIN INTEGERPOS z #-}\n")
        "INTEGERPOS needs a constructor of INTEGER";
      rejects ~bare:true
        (nat ^ integer ^ bind
       ^ "{-# BUILTIN INTEGERPOS pos #-}\n{-# BUILTIN INTEGERNEGSUC pos #-}\n")
        "INTEGERPOS and INTEGERNEGSUC need different constructors";
      List.iter
        (fun (definition, message) ->
          rejects ~bare:true
            (definition ^ "{-# BUILTIN EQUALITY E #-}\n")
            message)
        [
          ( "data E : Set where\n  refl : E\n",
            "the type of EQUALITY must be a polymorphic relation" );
          ( "data E : Set where\n  first second : E\n",
            "EQUALITY needs a datatype with exactly one constructor" );
          ( "record E {A : Set} (x y : A) : Set where\n",
            "EQUALITY must be a data type with a single constructor" );
          ( "data E {A : Set} (x : A) : A → Set where\n\
            \  same : (y : A) → E x y\n",
            "wrong type of constructor of EQUALITY" );
          ( "data E {A : Set} (x : A) : A → Set where\n  same : E x x → E x x\n",
            "wrong type of constructor of EQUALITY" );
          ( "data E {A : Set} (x : A) : A → Set where\n\
            \  same : (y : A) → E x x\n",
            "wrong type of constructor of EQUALITY" );
        ];
      (* Agda 2.8.0 also accepts an equality with both sides as indices
         and a constructor that takes the one value. *)
      accepts ~bare:true
        "data E {A : Set} : A → A → Set where\n\
        \  same : (x : A) → E x x\n\
         {-# BUILTIN EQUALITY E #-}\n")
