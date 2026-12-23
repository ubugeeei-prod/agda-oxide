(* Pinned file cases and their expected results. *)

type expectation =
  | Check of (int, string) result
  | Rejected_snapshot of string
  (* A check that stops at a resource bound, which is no diagnostic of the
     module: the CLI exits with 3. *)
  | Exhausted of string
  | Hir of string list
  | Lossless of string

let git path = ".x/fixtures/git/" ^ path

let agda2hs_includes =
  [ git "agda2hs/lib/base"; git "agda2hs/lib/containers/agda" ]

let cubical_includes = [ git "cubical" ]
let standard_includes = [ git "standard_library/src" ]
let categories_includes = git "agda_categories/src" :: standard_includes

(* A module of a pinned library that checks with [definitions] definitions,
   named by its path below the library's sources. *)

let agda2hs path definitions =
  (git "agda2hs/lib/" ^ path, agda2hs_includes, Check (Ok definitions))

let categories path definitions =
  ( git "agda_categories/src/Categories/" ^ path,
    categories_includes,
    Check (Ok definitions) )

let cubical path definitions =
  (git "cubical/Cubical/" ^ path, cubical_includes, Check (Ok definitions))

let standard path definitions =
  (git "standard_library/src/" ^ path, standard_includes, Check (Ok definitions))

(* A module whose syntax dump reproduces its bytes without a diagnostic. *)
let lossless path = (path, [], Lossless "")

(* The position of a case selects the shard that runs it. *)
let cases =
  [
    ( ".x/fixtures/owned/natural_limit.agda",
      [],
      Exhausted
        ".x/fixtures/owned/natural_limit.agda:7:11: resource: literal is \
         outside the supported range\n" );
    agda2hs "base/Haskell/Prim/Word.agda" 13;
    agda2hs "base/Haskell/Prim/Int.agda" 29;
    agda2hs "base/Haskell/Law/Int.agda" 1;
    agda2hs "base/Haskell/Prim/Double.agda" 6;
    agda2hs "base/Haskell/Prim/Strict.agda" 3;
    agda2hs "base/Haskell/Prim/Monoid.agda" 118;
    agda2hs "base/Haskell/Prim/Applicative.agda" 80;
    agda2hs "base/Haskell/Prim/Enum.agda" 149;
    agda2hs "base/Haskell/Prim/Traversable.agda" 45;
    agda2hs "base/Haskell/Data/Ord.agda" 2;
    agda2hs "base/Haskell/Extra/Dec.agda" 16;
    agda2hs "base/Haskell/Extra/Erase.agda" 18;
    agda2hs "base/Haskell/Control/Monad.agda" 1;
    agda2hs "base/Haskell/Prim/List.agda" 30;
    agda2hs "base/Haskell/Law/List.agda" 38;
    agda2hs "base/Haskell/Law/Eq/Def.agda" 21;
    agda2hs "base/Haskell/Law/Eq/Instances.agda" 51;
    agda2hs "base/Haskell/Law/Eq.agda" 0;
    agda2hs "base/Haskell/Law/Ord/Bool.agda" 14;
    agda2hs "base/Haskell/Law/Ord/Def.agda" 85;
    agda2hs "base/Haskell/Law/Ord/Maybe.agda" 50;
    agda2hs "base/Haskell/Law/Ord/Ordering.agda" 14;
    agda2hs "base/Haskell/Law/Ord.agda" 0;
    agda2hs "base/Haskell/Law.agda" 0;
    agda2hs "base/Haskell/Data/List.agda" 20;
    agda2hs "base/Haskell/Law/Num/Def.agda" 124;
    agda2hs "base/Haskell/Law/Num/Integer.agda" 76;
    agda2hs "base/Haskell/Law/Num/Nat.agda" 28;
    agda2hs "base/Haskell/Law/Num/Word.agda" 64;
    agda2hs "base/Haskell/Law/Num/Int.agda" 12;
    agda2hs "base/Haskell/Law/Num.agda" 0;
    agda2hs "base/Haskell/Extra/Delay.agda" 10;
    agda2hs "base/Haskell/Law/Applicative/FromMonad.agda" 8;
    agda2hs "base/Haskell/Law/Semigroup/Def.agda" 8;
    agda2hs "base/Haskell/Law/Monoid/Def.agda" 14;
    agda2hs "base/Haskell/Law/Monoid.agda" 0;
    agda2hs "base/Haskell/Law/Applicative/List.agda" 20;
    agda2hs "base/Haskell/Law/Applicative.agda" 0;
    agda2hs "containers/agda/Data/Map/Prop.agda" 84;
    agda2hs "containers/agda/Containers.agda" 0;
    categories "2-Category.agda" 1;
    categories "Category/Monoidal/Utilities.agda" 338;
    categories "Category/CMonoidEnriched.agda" 40;
    categories "Category/Construction/Path.agda" 55;
    categories "Category/Instance/FinCatShapes.agda" 484;
    categories "Category/Instance/Simplex.agda" 80;
    categories "Multi/Category/Indexed.agda" 22;
    categories "Functor/Properties.agda" 541;
    categories "Morphism/IsoEquiv.agda" 113;
    categories "Object/Initial.agda" 202;
    cubical "Core/Primitives.agda" 11;
    cubical "Foundations/Prelude.agda" 104;
    cubical "Core/Glue.agda" 21;
    cubical "Foundations/GroupoidLaws.agda" 59;
    cubical "Foundations/Isomorphism.agda" 117;
    cubical "HITs/PropositionalTruncation/Base.agda" 3;
    cubical "Foundations/Equiv.agda" 134;
    cubical "Functions/Fixpoint.agda" 9;
    cubical "Reflection/Base.agda" 9;
    cubical "Foundations/Univalence.agda" 89;
    cubical "Foundations/Transport.agda" 44;
    cubical "Foundations/Path.agda" 85;
    cubical "HITs/FreeGroupoid/Base.agda" 10;
    cubical "HITs/MappingCones/Base.agda" 8;
    cubical "HITs/TypeQuotients/Base.agda" 3;
    cubical "Relation/Nullary/Properties.agda" 66;
    cubical "Data/FinData/Base.agda" 17;
    cubical "Data/NatMinusOne/Base.agda" 9;
    cubical "Functions/FunExtEquiv.agda" 50;
    cubical "Foundations/Pointed/Base.agda" 50;
    cubical "Foundations/HLevels.agda" 195;
    cubical "Categories/Category/Base.agda" 61;
    cubical "Data/Unit/Properties.agda" 54;
    cubical "Data/Graph/Base.agda" 35;
    cubical "Data/Nat/Algebra.agda" 162;
    cubical "Data/NatMinusOne/Properties.agda" 5;
    cubical "Data/Prod/Properties.agda" 53;
    cubical "HITs/KleinBottle/Base.agda" 5;
    cubical "HITs/GroupoidTruncation/Base.agda" 3;
    cubical "HITs/2GroupoidTruncation/Base.agda" 3;
    cubical "HITs/SetQuotients/Base.agda" 4;
    standard "Data/Rational/Properties.agda" 2230;
    standard "Data/Rational/Solver.agda" 59;
    standard "Data/List/Fresh/Membership/Setoid/Properties.agda" 31;
    standard "Data/Tree/AVL/Indexed/Relation/Unary/Any/Properties.agda" 47;
    ( ".x/fixtures/git/cubical/Cubical/Data/Int/Divisibility.agda",
      cubical_includes,
      Rejected_snapshot "cubical_equiv_properties" );
    ( ".x/fixtures/git/cubical/Cubical/Displayed/Auto.agda",
      cubical_includes,
      Rejected_snapshot "cubical_equiv_properties" );
    standard "Algebra/Morphism/Construct/Composition.agda" 2401;
    standard "Algebra/Morphism/Construct/Terminal.agda" 28;
    standard "Algebra/Properties/CommutativeMonoid/Sum.agda" 183;
    standard "Algebra/Properties/CommutativeSemiring/Binomial.agda" 94;
    standard "Data/Char/Properties.agda" 47;
    standard "Data/Container/Any.agda" 0;
    standard "Data/Container/Indexed/Relation/Binary/Equality/Setoid.agda" 6;
    standard "Data/Container/Indexed/Relation/Binary/Pointwise.agda" 10;
    standard "Data/Container/Indexed/Relation/Binary/Pointwise/Properties.agda"
      4;
    standard "Data/Digit/Properties.agda" 4;
    standard "Data/Fin/Show.agda" 3;
    standard "Data/Graph/Acyclic.agda" 45;
    standard "Data/List/Instances.agda" 14;
    standard "Data/List/Membership/Propositional/Properties.agda" 147;
    standard "Data/List/Membership/Setoid/Properties.agda" 451;
    standard "Data/List/Relation/Binary/Sublist/DecPropositional.agda" 60;
    standard "Data/List/Relation/Ternary/Interleaving/Propositional.agda" 2;
    standard "Data/Nat/Show.agda" 16;
    standard "Data/Nat/Show/Properties.agda" 4;
    standard "Data/Product/Effectful/Right.agda" 83;
    standard "Data/Product/Relation/Binary/Pointwise/Dependent/WithK.agda" 5;
    standard "Data/Rational/Unnormalised.agda" 0;
    standard "Data/Record.agda" 33;
    standard "Data/String/Properties.agda" 27;
    standard "Data/Tree/AVL/Indexed.agda" 84;
    standard "Data/Vec/Effectful/Foldable.agda" 9;
    standard "Data/Vec/Relation/Binary/Equality/Cast.agda" 17;
    standard "Data/Word64/Base.agda" 4;
    standard "Data/Word64/Properties.agda" 17;
    standard "Function/HalfAdjointEquivalence.agda" 28;
    standard "Relation/Binary/HeterogeneousEquality/Quotients.agda" 149;
    standard "Relation/Binary/Indexed/Homogeneous/Definitions.agda" 10;
    standard "Relation/Binary/Properties/StrictTotalOrder.agda" 111;
    standard "Text/Regex/Base.agda" 35;
    standard "Text/Regex/Properties.agda" 93;
    standard "Data/Vec/Relation/Unary/AllPairs/Properties.agda" 7;
    ("agda-oxide/semantics/elab/expressions/binders.agda", [], Check (Ok 62));
    cubical "Foundations/Cubes/Base.agda" 33;
    cubical "Foundations/Cubes/Dependent.agda" 18;
    cubical "Data/Containers/InductiveContainers.agda" 18;
    cubical "Foundations/Cubes/Subtypes.agda" 24;
    cubical "Foundations/Cubes/HLevels.agda" 15;
    cubical "Foundations/Cubes.agda" 42;
    cubical "Experiments/FunExtFromUA.agda" 33;
    standard
      "Data/List/Relation/Binary/Sublist/Propositional/Example/UniqueBoundVariables.agda"
      99;
    cubical "Structures/Product.agda" 5;
    cubical "Codata/M/MRecord.agda" 11;
    cubical "Codata/Containers/Coalgebras.agda" 11;
    standard "Data/Product/Function/Dependent/Setoid.agda" 45;
    standard "Data/Product/Function/Dependent/Setoid/WithK.agda" 0;
    standard "Data/Product/Function/Dependent/Propositional/WithK.agda" 2;
    standard "Codata/Sized/Stream/Bisimilarity.agda" 51;
    standard "Codata/Sized/Stream/Properties.agda" 45;
    standard "Codata/Sized/Colist/Bisimilarity.agda" 53;
    standard "Codata/Sized/M/Bisimilarity.agda" 13;
    cubical "Categories/Constructions/BinProduct.agda" 40;
    cubical "Categories/Displayed/BinProduct.agda" 58;
    cubical "Data/NatPlusOne/MoreNats/AssocNat/Base.agda" 11;
    cubical "HITs/AssocList/Base.agda" 10;
    cubical "HITs/FreeComMonoids/Base.agda" 12;
    cubical "HITs/SetCoequalizer.agda" 0;
    cubical "HITs/SetCoequalizer/Properties.agda" 11;
    cubical "Structures/Transfer.agda" 4;
    standard "Text/Pretty/Core.agda" 153;
    standard "Text/Pretty.agda" 70;
    cubical "Categories/Constructions/Opposite.agda" 4;
    cubical "Categories/Constructions/Slice/Base.agda" 126;
    standard "Data/List/Membership/Propositional/Properties/WithK.agda" 34;
    standard "Data/List/Relation/Binary/BagAndSetEquality.agda" 233;
    standard
      "Data/List/Relation/Binary/Permutation/Propositional/Properties/WithK.agda"
      4;
    standard "Effect/Monad/Partiality.agda" 466;
    standard "Effect/Monad/Partiality/Instances.agda" 1;
    standard "Data/Trie.agda" 78;
    standard "Data/Trie/NonEmpty.agda" 110;
    standard "Data/Vec/Functional/Relation/Unary/All/Properties.agda" 17;
    standard "Algebra/Module/Structures/Biased.agda" 329;
    standard "Algebra/Module.agda" 0;
    standard "Algebra/Properties/Lattice.agda" 87;
    standard "Algebra/Properties/DistributiveLattice.agda" 97;
    standard "Induction/InfiniteDescent.agda" 52;
    standard "Relation/Binary/Construct/Closure/Equivalence.agda" 18;
    standard "Relation/Binary/Construct/Closure/Equivalence/Properties.agda" 5;
    standard "Relation/Binary/Rewriting.agda" 43;
    standard "Data/Fin/Induction.agda" 42;
    standard "Data/Fin/Substitution/Lemmas.agda" 999;
    standard "Data/Fin/Substitution/List.agda" 110;
    standard "Data/Fin/Substitution/Example.agda" 131;
    ( ".x/fixtures/git/standard_library/src/Data/List/Kleene/AsList.agda",
      standard_includes,
      Hir
        [
          "fn @Data.List.Kleene.AsList.scanr";
          "fn @Data.List.Kleene.AsList.scanl";
        ] );
    ( ".x/fixtures/git/standard_library/src/Function/Strict.agda",
      standard_includes,
      Hir [ "fn @\"Function.Strict._$!_"; "fn @\"Function.Strict._!|>_" ] );
    ("agda-oxide/lint/lint.agda", [], Hir [ "data @lint._≤_"; "ctor #lint.z≤n" ]);
    ( "agda-oxide/semantics/core/rename/rename.agda",
      [],
      Hir [ "fn @\"rename._⟨_⟩"; "fn @rename.map" ] );
    ( "agda-oxide/semantics/core/term/term.agda",
      [],
      Hir [ "fn @term.size"; "fn @term.fresh" ] );
    ( "agda-oxide/semantics/elab/expressions/expression.agda",
      [],
      Hir
        [
          "fn @expression.InferredLocal.id";
          "fn @expression.InferredLocal.apply-first";
        ] );
    ( "agda-oxide/semantics/elab/notations/operators.agda",
      [],
      Hir [ "fn @operators.foldl"; "fn @operators._∷ʳ_" ] );
    ( "agda-oxide/semantics/elab/clauses/patterns.agda",
      [],
      Hir
        [
          "fn @patterns_arguments.LiteralPatterns.classify";
          "fn @patterns_arguments.LiteralPatterns.character";
        ] );
    ( "agda-oxide/semantics/elab/expressions/telescopes.agda",
      [],
      Hir [ "fn @telescopes.Apply.apply"; "fn @telescopes.two-universes" ] );
    ( "agda-oxide/semantics/library/library.agda",
      [],
      Hir
        [
          "fn @\"builtin_types.+-∸-cancel";
          "fn @builtin_types.∸-self";
          " = char-is-hex-digit\n";
          " = string-equal\n";
          "[builtin=nat-div-helper]";
        ] );
    lossless
      ".x/fixtures/git/agda/src/data/lib/prim/Agda/Builtin/Char/Properties.agda";
    lossless ".x/fixtures/git/agda2hs/lib/base/Haskell/Control/Exception.agda";
    lossless
      ".x/fixtures/git/agda_categories/src/Categories/Category/Unbundled/Properties.agda";
    lossless
      ".x/fixtures/git/agda_categories/src/Categories/Diagram/End/Properties.agda";
    lossless ".x/fixtures/git/cubical/Cubical/Foundations/Cubes/Base.agda";
    lossless
      ".x/fixtures/git/standard_library/src/Algebra/Construct/Initial.agda";
    lossless ".x/fixtures/git/standard_library/src/Data/List/Fresh.agda";
    lossless
      ".x/fixtures/git/standard_library/src/Data/Vec/Relation/Binary/Pointwise/Extensional.agda";
    lossless
      ".x/fixtures/git/standard_library/src/Tactic/RingSolver/Core/Polynomial/Homomorphism/Addition.agda";
    lossless "agda-oxide/semantics/elab/expressions/auxiliary.agda";
    lossless "agda-oxide/semantics/elab/declarations/declarations.agda";
    lossless "agda-oxide/semantics/elab/expressions/expression.agda";
    lossless "agda-oxide/semantics/elab/datatypes/records.agda";
    lossless "agda-oxide/semantics/library/library.agda";
  ]
