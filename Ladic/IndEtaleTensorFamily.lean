/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleTensorCover
public import Ladic.ScalarExtensionPairPushout
public import Ladic.SheafMultifork
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The tensor-cover Čech diagram as endofunctors, including all mixed
pairwise overlaps. -/
noncomputable def indEtaleTensorFamilyIndex (R : Type u) [CommRing R]
    {K : Type u} (B : K → IndEtaleAlgebra R) :
    MulticospanIndex (MulticospanShape.prod K)
      (IndEtaleAlgebra R ⥤ IndEtaleAlgebra R) where
  left k := indEtaleTensor R (B k).obj (B k).property
  right k := indEtaleTensor R (B k.1).obj (B k.1).property ⋙
    indEtaleTensor R (B k.2).obj (B k.2).property
  fst k := Functor.whiskerLeft (indEtaleTensor R (B k.1).obj (B k.1).property)
    (indEtaleTensorUnit R (B k.2).obj (B k.2).property)
  snd k := Functor.whiskerRight (indEtaleTensorUnit R (B k.1).obj (B k.1).property)
    (indEtaleTensor R (B k.2).obj (B k.2).property)

/-- The tensor-unit maps form the augmented family cone. -/
noncomputable def indEtaleTensorFamilyCone (R : Type u) [CommRing R]
    {K : Type u} (B : K → IndEtaleAlgebra R) :
    Multifork (indEtaleTensorFamilyIndex R B) :=
  Multifork.ofι _ (𝟭 _) (fun k => indEtaleTensorUnit R (B k).obj (B k).property)
    (fun k => by
      apply NatTrans.ext
      funext A
      exact ((indEtaleTensorUnit R (B k.2).obj (B k.2).property).naturality
        ((indEtaleTensorUnit R (B k.1).obj (B k.1).property).app A)).symm)

/-- Every mixed overlap in this diagram is a pullback on the opposite
algebra category. -/
theorem indEtaleTensorFamily_isPullback (R : Type u) [CommRing R]
    {K : Type u} (B : K → IndEtaleAlgebra R) (A : IndEtaleAlgebra R) (k : K × K) :
    IsPullback (((indEtaleTensorFamilyIndex R B).fst k).app A).op
      (((indEtaleTensorFamilyIndex R B).snd k).app A).op
      (((indEtaleTensorFamilyCone R B).ι k.1).app A).op
      (((indEtaleTensorFamilyCone R B).ι k.2).app A).op := by
  apply IsPullback.of_map_of_faithful (indEtaleAlgebraSpec R)
  exact (indEtaleAlgebraSpec_isPullback R _ _ _ _
    (commAlgScalarUnit_pair_isPushout R (B k.1).obj (B k.2).obj A.obj)).flip

end Ladic
