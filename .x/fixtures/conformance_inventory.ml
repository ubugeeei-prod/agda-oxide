(* Pinned file cases and their expected results. *)

type expectation =
  | Check of (int, string) result
  | Rejected_snapshot of string
  (* A check that stops at a resource bound, which is no diagnostic of the
     module: the CLI exits with 3. *)
  | Exhausted of string
  | Hir of string list
  | Lossless of string

let cases =
  let haskell =
    [
      ".x/fixtures/git/agda2hs/lib/base";
      ".x/fixtures/git/agda2hs/lib/containers/agda";
    ]
  in
  [
    ( ".x/fixtures/owned/natural_limit.agda",
      [],
      Exhausted
        ".x/fixtures/owned/natural_limit.agda:7:11: resource: literal is \
         outside the supported range\n" );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Prim/Word.agda",
      haskell,
      Check (Ok 13) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Prim/Int.agda",
      haskell,
      Check (Ok 29) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Int.agda",
      haskell,
      Check (Ok 1) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Prim/Double.agda",
      haskell,
      Check (Ok 6) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Prim/Strict.agda",
      haskell,
      Check (Ok 3) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Prim/Monoid.agda",
      haskell,
      Check (Ok 118) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Prim/Applicative.agda",
      haskell,
      Check (Ok 80) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Prim/Enum.agda",
      haskell,
      Check (Ok 149) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Prim/Traversable.agda",
      haskell,
      Check (Ok 45) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Data/Ord.agda",
      haskell,
      Check (Ok 2) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Extra/Dec.agda",
      haskell,
      Check (Ok 16) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Extra/Erase.agda",
      haskell,
      Check (Ok 18) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Control/Monad.agda",
      haskell,
      Check (Ok 1) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Prim/List.agda",
      haskell,
      Check (Ok 30) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/List.agda",
      haskell,
      Check (Ok 38) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Eq/Def.agda",
      haskell,
      Check (Ok 21) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Eq/Instances.agda",
      haskell,
      Check (Ok 51) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Eq.agda",
      haskell,
      Check (Ok 0) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Ord/Bool.agda",
      haskell,
      Check (Ok 14) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Ord/Def.agda",
      haskell,
      Check (Ok 85) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Ord/Maybe.agda",
      haskell,
      Check (Ok 50) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Ord/Ordering.agda",
      haskell,
      Check (Ok 14) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Ord.agda",
      haskell,
      Check (Ok 0) );
    (".x/fixtures/git/agda2hs/lib/base/Haskell/Law.agda", haskell, Check (Ok 0));
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Data/List.agda",
      haskell,
      Check (Ok 20) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Num/Def.agda",
      haskell,
      Check (Ok 124) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Num/Integer.agda",
      haskell,
      Check (Ok 76) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Num/Nat.agda",
      haskell,
      Check (Ok 28) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Num/Word.agda",
      haskell,
      Check (Ok 64) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Num/Int.agda",
      haskell,
      Check (Ok 12) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Num.agda",
      haskell,
      Check (Ok 0) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Extra/Delay.agda",
      haskell,
      Check (Ok 10) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Applicative/FromMonad.agda",
      haskell,
      Check (Ok 8) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Semigroup/Def.agda",
      haskell,
      Check (Ok 8) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Monoid/Def.agda",
      haskell,
      Check (Ok 14) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Monoid.agda",
      haskell,
      Check (Ok 0) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Applicative/List.agda",
      haskell,
      Check (Ok 20) );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Law/Applicative.agda",
      haskell,
      Check (Ok 0) );
    ( ".x/fixtures/git/agda2hs/lib/containers/agda/Data/Map/Prop.agda",
      haskell,
      Check (Ok 84) );
    ( ".x/fixtures/git/agda2hs/lib/containers/agda/Containers.agda",
      haskell,
      Check (Ok 0) );
    ( ".x/fixtures/git/agda_categories/src/Categories/2-Category.agda",
      [
        ".x/fixtures/git/agda_categories/src";
        ".x/fixtures/git/standard_library/src";
      ],
      Check (Ok 1) );
    ( ".x/fixtures/git/agda_categories/src/Categories/Category/Monoidal/Utilities.agda",
      [
        ".x/fixtures/git/agda_categories/src";
        ".x/fixtures/git/standard_library/src";
      ],
      Check (Ok 338) );
    ( ".x/fixtures/git/agda_categories/src/Categories/Category/CMonoidEnriched.agda",
      [
        ".x/fixtures/git/agda_categories/src";
        ".x/fixtures/git/standard_library/src";
      ],
      Check (Ok 40) );
    ( ".x/fixtures/git/agda_categories/src/Categories/Category/Construction/Path.agda",
      [
        ".x/fixtures/git/agda_categories/src";
        ".x/fixtures/git/standard_library/src";
      ],
      Check (Ok 55) );
    ( ".x/fixtures/git/agda_categories/src/Categories/Category/Instance/FinCatShapes.agda",
      [
        ".x/fixtures/git/agda_categories/src";
        ".x/fixtures/git/standard_library/src";
      ],
      Check (Ok 484) );
    ( ".x/fixtures/git/agda_categories/src/Categories/Category/Instance/Simplex.agda",
      [
        ".x/fixtures/git/agda_categories/src";
        ".x/fixtures/git/standard_library/src";
      ],
      Check (Ok 80) );
    ( ".x/fixtures/git/agda_categories/src/Categories/Multi/Category/Indexed.agda",
      [
        ".x/fixtures/git/agda_categories/src";
        ".x/fixtures/git/standard_library/src";
      ],
      Check (Ok 22) );
    ( ".x/fixtures/git/agda_categories/src/Categories/Functor/Properties.agda",
      [
        ".x/fixtures/git/agda_categories/src";
        ".x/fixtures/git/standard_library/src";
      ],
      Check (Ok 541) );
    ( ".x/fixtures/git/agda_categories/src/Categories/Morphism/IsoEquiv.agda",
      [
        ".x/fixtures/git/agda_categories/src";
        ".x/fixtures/git/standard_library/src";
      ],
      Check (Ok 113) );
    ( ".x/fixtures/git/agda_categories/src/Categories/Object/Initial.agda",
      [
        ".x/fixtures/git/agda_categories/src";
        ".x/fixtures/git/standard_library/src";
      ],
      Check (Ok 202) );
    ( ".x/fixtures/git/cubical/Cubical/Core/Primitives.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 11) );
    ( ".x/fixtures/git/cubical/Cubical/Foundations/Prelude.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 104) );
    ( ".x/fixtures/git/cubical/Cubical/Core/Glue.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 21) );
    ( ".x/fixtures/git/cubical/Cubical/Foundations/GroupoidLaws.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 59) );
    ( ".x/fixtures/git/cubical/Cubical/Foundations/Isomorphism.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 117) );
    ( ".x/fixtures/git/cubical/Cubical/HITs/PropositionalTruncation/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 3) );
    ( ".x/fixtures/git/cubical/Cubical/Foundations/Equiv.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 134) );
    ( ".x/fixtures/git/cubical/Cubical/Functions/Fixpoint.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 9) );
    ( ".x/fixtures/git/cubical/Cubical/Reflection/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 9) );
    ( ".x/fixtures/git/cubical/Cubical/Foundations/Univalence.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 89) );
    ( ".x/fixtures/git/cubical/Cubical/Foundations/Transport.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 44) );
    ( ".x/fixtures/git/cubical/Cubical/Foundations/Path.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 85) );
    ( ".x/fixtures/git/cubical/Cubical/HITs/FreeGroupoid/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 10) );
    ( ".x/fixtures/git/cubical/Cubical/HITs/MappingCones/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 8) );
    ( ".x/fixtures/git/cubical/Cubical/HITs/TypeQuotients/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 3) );
    ( ".x/fixtures/git/cubical/Cubical/Relation/Nullary/Properties.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 66) );
    ( ".x/fixtures/git/cubical/Cubical/Data/FinData/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 17) );
    ( ".x/fixtures/git/cubical/Cubical/Data/NatMinusOne/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 9) );
    ( ".x/fixtures/git/cubical/Cubical/Functions/FunExtEquiv.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 50) );
    ( ".x/fixtures/git/cubical/Cubical/Foundations/Pointed/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 50) );
    ( ".x/fixtures/git/cubical/Cubical/Foundations/HLevels.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 195) );
    ( ".x/fixtures/git/cubical/Cubical/Categories/Category/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 61) );
    ( ".x/fixtures/git/cubical/Cubical/Data/Unit/Properties.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 54) );
    ( ".x/fixtures/git/cubical/Cubical/Data/Graph/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 35) );
    ( ".x/fixtures/git/cubical/Cubical/Data/Nat/Algebra.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 162) );
    ( ".x/fixtures/git/cubical/Cubical/Data/NatMinusOne/Properties.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 5) );
    ( ".x/fixtures/git/cubical/Cubical/Data/Prod/Properties.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 53) );
    ( ".x/fixtures/git/cubical/Cubical/HITs/KleinBottle/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 5) );
    ( ".x/fixtures/git/cubical/Cubical/HITs/GroupoidTruncation/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 3) );
    ( ".x/fixtures/git/cubical/Cubical/HITs/2GroupoidTruncation/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 3) );
    ( ".x/fixtures/git/cubical/Cubical/HITs/SetQuotients/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 4) );
    ( ".x/fixtures/git/standard_library/src/Data/Rational/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 2230) );
    ( ".x/fixtures/git/standard_library/src/Data/Rational/Solver.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 59) );
    ( ".x/fixtures/git/standard_library/src/Data/List/Fresh/Membership/Setoid/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 31) );
    ( ".x/fixtures/git/standard_library/src/Data/Tree/AVL/Indexed/Relation/Unary/Any/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 47) );
    ( ".x/fixtures/git/cubical/Cubical/Data/Int/Divisibility.agda",
      [ ".x/fixtures/git/cubical" ],
      Rejected_snapshot "cubical_equiv_properties" );
    ( ".x/fixtures/git/cubical/Cubical/Displayed/Auto.agda",
      [ ".x/fixtures/git/cubical" ],
      Rejected_snapshot "cubical_equiv_properties" );
    ( ".x/fixtures/git/standard_library/src/Algebra/Morphism/Construct/Composition.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 2401) );
    ( ".x/fixtures/git/standard_library/src/Algebra/Morphism/Construct/Terminal.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 28) );
    ( ".x/fixtures/git/standard_library/src/Algebra/Properties/CommutativeMonoid/Sum.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 183) );
    ( ".x/fixtures/git/standard_library/src/Algebra/Properties/CommutativeSemiring/Binomial.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 94) );
    ( ".x/fixtures/git/standard_library/src/Data/Char/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 47) );
    ( ".x/fixtures/git/standard_library/src/Data/Container/Any.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 0) );
    ( ".x/fixtures/git/standard_library/src/Data/Container/Indexed/Relation/Binary/Equality/Setoid.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 6) );
    ( ".x/fixtures/git/standard_library/src/Data/Container/Indexed/Relation/Binary/Pointwise.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 10) );
    ( ".x/fixtures/git/standard_library/src/Data/Container/Indexed/Relation/Binary/Pointwise/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 4) );
    ( ".x/fixtures/git/standard_library/src/Data/Digit/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 4) );
    ( ".x/fixtures/git/standard_library/src/Data/Fin/Show.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 3) );
    ( ".x/fixtures/git/standard_library/src/Data/Graph/Acyclic.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 45) );
    ( ".x/fixtures/git/standard_library/src/Data/List/Instances.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 14) );
    ( ".x/fixtures/git/standard_library/src/Data/List/Membership/Propositional/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 147) );
    ( ".x/fixtures/git/standard_library/src/Data/List/Membership/Setoid/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 451) );
    ( ".x/fixtures/git/standard_library/src/Data/List/Relation/Binary/Sublist/DecPropositional.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 60) );
    ( ".x/fixtures/git/standard_library/src/Data/List/Relation/Ternary/Interleaving/Propositional.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 2) );
    ( ".x/fixtures/git/standard_library/src/Data/Nat/Show.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 16) );
    ( ".x/fixtures/git/standard_library/src/Data/Nat/Show/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 4) );
    ( ".x/fixtures/git/standard_library/src/Data/Product/Effectful/Right.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 83) );
    ( ".x/fixtures/git/standard_library/src/Data/Product/Relation/Binary/Pointwise/Dependent/WithK.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 5) );
    ( ".x/fixtures/git/standard_library/src/Data/Rational/Unnormalised.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 0) );
    ( ".x/fixtures/git/standard_library/src/Data/Record.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 33) );
    ( ".x/fixtures/git/standard_library/src/Data/String/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 27) );
    ( ".x/fixtures/git/standard_library/src/Data/Tree/AVL/Indexed.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 84) );
    ( ".x/fixtures/git/standard_library/src/Data/Vec/Effectful/Foldable.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 9) );
    ( ".x/fixtures/git/standard_library/src/Data/Vec/Relation/Binary/Equality/Cast.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 17) );
    ( ".x/fixtures/git/standard_library/src/Data/Word64/Base.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 4) );
    ( ".x/fixtures/git/standard_library/src/Data/Word64/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 17) );
    ( ".x/fixtures/git/standard_library/src/Function/HalfAdjointEquivalence.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 28) );
    ( ".x/fixtures/git/standard_library/src/Relation/Binary/HeterogeneousEquality/Quotients.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 149) );
    ( ".x/fixtures/git/standard_library/src/Relation/Binary/Indexed/Homogeneous/Definitions.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 10) );
    ( ".x/fixtures/git/standard_library/src/Relation/Binary/Properties/StrictTotalOrder.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 111) );
    ( ".x/fixtures/git/standard_library/src/Text/Regex/Base.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 35) );
    ( ".x/fixtures/git/standard_library/src/Text/Regex/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 93) );
    ( ".x/fixtures/git/standard_library/src/Data/Vec/Relation/Unary/AllPairs/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 7) );
    ("agda-oxide/semantics/elab/expressions/binders.agda", [], Check (Ok 62));
    ( ".x/fixtures/git/cubical/Cubical/Foundations/Cubes/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 33) );
    ( ".x/fixtures/git/cubical/Cubical/Foundations/Cubes/Dependent.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 18) );
    ( ".x/fixtures/git/cubical/Cubical/Data/Containers/InductiveContainers.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 18) );
    ( ".x/fixtures/git/cubical/Cubical/Foundations/Cubes/Subtypes.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 24) );
    ( ".x/fixtures/git/cubical/Cubical/Foundations/Cubes/HLevels.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 15) );
    ( ".x/fixtures/git/cubical/Cubical/Foundations/Cubes.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 42) );
    ( ".x/fixtures/git/cubical/Cubical/Experiments/FunExtFromUA.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 33) );
    ( ".x/fixtures/git/standard_library/src/Data/List/Relation/Binary/Sublist/Propositional/Example/UniqueBoundVariables.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 99) );
    ( ".x/fixtures/git/cubical/Cubical/Structures/Product.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 5) );
    ( ".x/fixtures/git/cubical/Cubical/Codata/M/MRecord.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 11) );
    ( ".x/fixtures/git/cubical/Cubical/Codata/Containers/Coalgebras.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 11) );
    ( ".x/fixtures/git/standard_library/src/Data/Product/Function/Dependent/Setoid.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 45) );
    ( ".x/fixtures/git/standard_library/src/Data/Product/Function/Dependent/Setoid/WithK.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 0) );
    ( ".x/fixtures/git/standard_library/src/Data/Product/Function/Dependent/Propositional/WithK.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 2) );
    ( ".x/fixtures/git/standard_library/src/Codata/Sized/Stream/Bisimilarity.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 51) );
    ( ".x/fixtures/git/standard_library/src/Codata/Sized/Stream/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 45) );
    ( ".x/fixtures/git/standard_library/src/Codata/Sized/Colist/Bisimilarity.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 53) );
    ( ".x/fixtures/git/standard_library/src/Codata/Sized/M/Bisimilarity.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 13) );
    ( ".x/fixtures/git/cubical/Cubical/Categories/Constructions/BinProduct.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 40) );
    ( ".x/fixtures/git/cubical/Cubical/Categories/Displayed/BinProduct.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 58) );
    ( ".x/fixtures/git/cubical/Cubical/Data/NatPlusOne/MoreNats/AssocNat/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 11) );
    ( ".x/fixtures/git/cubical/Cubical/HITs/AssocList/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 10) );
    ( ".x/fixtures/git/cubical/Cubical/HITs/FreeComMonoids/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 12) );
    ( ".x/fixtures/git/cubical/Cubical/HITs/SetCoequalizer.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 0) );
    ( ".x/fixtures/git/cubical/Cubical/HITs/SetCoequalizer/Properties.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 11) );
    ( ".x/fixtures/git/cubical/Cubical/Structures/Transfer.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 4) );
    ( ".x/fixtures/git/standard_library/src/Text/Pretty/Core.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 153) );
    ( ".x/fixtures/git/standard_library/src/Text/Pretty.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 70) );
    ( ".x/fixtures/git/cubical/Cubical/Categories/Constructions/Opposite.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 4) );
    ( ".x/fixtures/git/cubical/Cubical/Categories/Constructions/Slice/Base.agda",
      [ ".x/fixtures/git/cubical" ],
      Check (Ok 126) );
    ( ".x/fixtures/git/standard_library/src/Data/List/Membership/Propositional/Properties/WithK.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 34) );
    ( ".x/fixtures/git/standard_library/src/Data/List/Relation/Binary/BagAndSetEquality.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 233) );
    ( ".x/fixtures/git/standard_library/src/Data/List/Relation/Binary/Permutation/Propositional/Properties/WithK.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 4) );
    ( ".x/fixtures/git/standard_library/src/Effect/Monad/Partiality.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 466) );
    ( ".x/fixtures/git/standard_library/src/Effect/Monad/Partiality/Instances.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 1) );
    ( ".x/fixtures/git/standard_library/src/Data/Trie.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 78) );
    ( ".x/fixtures/git/standard_library/src/Data/Trie/NonEmpty.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 110) );
    ( ".x/fixtures/git/standard_library/src/Data/Vec/Functional/Relation/Unary/All/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 17) );
    ( ".x/fixtures/git/standard_library/src/Algebra/Module/Structures/Biased.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 329) );
    ( ".x/fixtures/git/standard_library/src/Algebra/Module.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 0) );
    ( ".x/fixtures/git/standard_library/src/Algebra/Properties/Lattice.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 87) );
    ( ".x/fixtures/git/standard_library/src/Algebra/Properties/DistributiveLattice.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 97) );
    ( ".x/fixtures/git/standard_library/src/Induction/InfiniteDescent.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 52) );
    ( ".x/fixtures/git/standard_library/src/Relation/Binary/Construct/Closure/Equivalence.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 18) );
    ( ".x/fixtures/git/standard_library/src/Relation/Binary/Construct/Closure/Equivalence/Properties.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 5) );
    ( ".x/fixtures/git/standard_library/src/Relation/Binary/Rewriting.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 43) );
    ( ".x/fixtures/git/standard_library/src/Data/Fin/Induction.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 42) );
    ( ".x/fixtures/git/standard_library/src/Data/Fin/Substitution/Lemmas.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 999) );
    ( ".x/fixtures/git/standard_library/src/Data/Fin/Substitution/List.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 110) );
    ( ".x/fixtures/git/standard_library/src/Data/Fin/Substitution/Example.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Check (Ok 131) );
    ( ".x/fixtures/git/standard_library/src/Data/List/Kleene/AsList.agda",
      [ ".x/fixtures/git/standard_library/src" ],
      Hir
        [
          "fn @Data.List.Kleene.AsList.scanr";
          "fn @Data.List.Kleene.AsList.scanl";
        ] );
    ( ".x/fixtures/git/standard_library/src/Function/Strict.agda",
      [ ".x/fixtures/git/standard_library/src" ],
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
    ( ".x/fixtures/git/agda/src/data/lib/prim/Agda/Builtin/Char/Properties.agda",
      [],
      Lossless "" );
    ( ".x/fixtures/git/agda2hs/lib/base/Haskell/Control/Exception.agda",
      [],
      Lossless "" );
    ( ".x/fixtures/git/agda_categories/src/Categories/Category/Unbundled/Properties.agda",
      [],
      Lossless "" );
    ( ".x/fixtures/git/agda_categories/src/Categories/Diagram/End/Properties.agda",
      [],
      Lossless "" );
    ( ".x/fixtures/git/cubical/Cubical/Foundations/Cubes/Base.agda",
      [],
      Lossless "" );
    ( ".x/fixtures/git/standard_library/src/Algebra/Construct/Initial.agda",
      [],
      Lossless "" );
    ( ".x/fixtures/git/standard_library/src/Data/List/Fresh.agda",
      [],
      Lossless "" );
    ( ".x/fixtures/git/standard_library/src/Data/Vec/Relation/Binary/Pointwise/Extensional.agda",
      [],
      Lossless "" );
    ( ".x/fixtures/git/standard_library/src/Tactic/RingSolver/Core/Polynomial/Homomorphism/Addition.agda",
      [],
      Lossless "" );
    ("agda-oxide/semantics/elab/expressions/auxiliary.agda", [], Lossless "");
    ("agda-oxide/semantics/elab/declarations/declarations.agda", [], Lossless "");
    ("agda-oxide/semantics/elab/expressions/expression.agda", [], Lossless "");
    ("agda-oxide/semantics/elab/datatypes/records.agda", [], Lossless "");
    ("agda-oxide/semantics/library/library.agda", [], Lossless "");
  ]
