/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenModuleAdjunction
public import Ladic.CoefficientOpenExtension
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

@[expose] public section

/-! # Exact open extension for continuous coefficient modules

For an open immersion, the module-sheaf extension is left adjoint to
restriction via the slice equivalence. Forgetting coefficients recovers the
abelian restriction functor. Exactness gives a functor on chosen unbounded
derived categories, with shift compatibility, preservation of distinguished
triangles, and comparisons on complexes and single objects. This uses
Mathlib's exact-functor localization, the standard construction recorded in
Stacks 13.15.1 and 13.16.9.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u w₁ w₂
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
noncomputable def moduleSheafPushforwardForgetIso
    {C : Type*} [Category* C] {D : Type*} [Category* D]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology D} {F : C ⥤ D}
    {S : Sheaf J RingCat.{u}} {R : Sheaf J' RingCat.{u}}
    [F.IsContinuous J J']
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J J').obj R) :
    SheafOfModules.pushforward.{w₁} φ ⋙ SheafOfModules.toSheaf S ≅
      SheafOfModules.toSheaf R ⋙ F.sheafPushforwardContinuous Ab.{w₁} J J' :=
  Iso.refl _

variable {X Y : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (j : Y ⟶ X) [IsOpenImmersion j]

noncomputable def largeCoefficientOpenRestriction :
    SheafOfModules.{u + 1} (largeCoefficientRing X K) ⥤
      SheafOfModules.{u + 1} (largeCoefficientRing Y K) :=
  SheafOfModules.overFunctor (largeCoefficientRing X K) (ProEt.mk j) ⋙
    (proetaleSliceModuleEquivalence.{u,u + 1,u + 1} (ProEt.mk j) (ULift.{u + 1} K)).functor

noncomputable def largeCoefficientOpenRestrictionCompForgetIso :
    largeCoefficientOpenRestriction K j ⋙ SheafOfModules.toSheaf (largeCoefficientRing Y K) ≅
      SheafOfModules.toSheaf (largeCoefficientRing X K) ⋙ proetaleOpenRestriction j := by
  letI : (proetaleSliceInverse (ProEt.mk j)).IsContinuous (ProEt.topology Y)
      ((ProEt.topology X).over (ProEt.mk j)) := proetaleSliceInverse_continuous (ProEt.mk j)
  exact Functor.isoWhiskerLeft (SheafOfModules.overFunctor (largeCoefficientRing X K) (ProEt.mk j))
    (moduleSheafPushforwardForgetIso (F := proetaleSliceInverse (ProEt.mk j)) (𝟙 _)) ≪≫
  Functor.isoWhiskerRight
    (moduleSheafPushforwardForgetIso (F := Over.forget (ProEt.mk j)) (𝟙 _))
    (proetaleSliceSheafEquivalence (ProEt.mk j) Ab.{u + 1}).functor

noncomputable def largeCoefficientOpenExtensionAdjunction :
    largeCoefficientOpenExtension K j ⊣ largeCoefficientOpenRestriction K j :=
  (proetaleSliceModuleEquivalence.{u,u + 1,u + 1} (ProEt.mk j)
    (ULift.{u + 1} K)).symm.toAdjunction.comp
      (openExtensionModuleSheafAdjunction.{u + 1,u,u + 1,u + 1} (ProEt.mk j)
        (proetaleOpen_isSubterminal j) (largeCoefficientRing X K))

instance largeCoefficientOpenExtension_isLeftAdjoint :
    (largeCoefficientOpenExtension K j).IsLeftAdjoint :=
  (largeCoefficientOpenExtensionAdjunction K j).isLeftAdjoint

instance largeCoefficientOpenExtension_preservesFiniteColimits :
    PreservesFiniteColimits (largeCoefficientOpenExtension K j) := by infer_instance

instance largeCoefficientOpenExtension_preservesHomology :
    (largeCoefficientOpenExtension K j).PreservesHomology := by infer_instance

theorem largeCoefficientOpenExtension_shortExact
    (S : ShortComplex (SheafOfModules.{u + 1} (largeCoefficientRing Y K))) (hS : S.ShortExact) :
    (S.map (largeCoefficientOpenExtension K j)).ShortExact :=
  hS.map_of_exact (largeCoefficientOpenExtension K j)

variable [HasDerivedCategory.{w₁} (SheafOfModules.{u + 1} (largeCoefficientRing Y K))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u + 1} (largeCoefficientRing X K))]

noncomputable def largeCoefficientOpenExtensionDerived :
    DerivedCategory (SheafOfModules.{u + 1} (largeCoefficientRing Y K)) ⥤
      DerivedCategory (SheafOfModules.{u + 1} (largeCoefficientRing X K)) :=
  (largeCoefficientOpenExtension K j).mapDerivedCategory

noncomputable instance largeCoefficientOpenExtensionDerived_commShift :
    (largeCoefficientOpenExtensionDerived K j).CommShift ℤ := by
  unfold largeCoefficientOpenExtensionDerived
  infer_instance

instance largeCoefficientOpenExtensionDerived_isTriangulated :
    (largeCoefficientOpenExtensionDerived K j).IsTriangulated := by
  unfold largeCoefficientOpenExtensionDerived
  infer_instance

noncomputable def largeCoefficientOpenExtensionDerivedFactors :
    DerivedCategory.Q ⋙ largeCoefficientOpenExtensionDerived K j ≅
      (largeCoefficientOpenExtension K j).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q :=
  (largeCoefficientOpenExtension K j).mapDerivedCategoryFactors

noncomputable def largeCoefficientOpenExtensionDerivedSingle (n : ℤ) :
    DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (largeCoefficientRing Y K)) n ⋙
      largeCoefficientOpenExtensionDerived K j ≅
    largeCoefficientOpenExtension K j ⋙
      DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (largeCoefficientRing X K)) n :=
  (largeCoefficientOpenExtension K j).mapDerivedCategorySingleFunctor n

end Ladic
