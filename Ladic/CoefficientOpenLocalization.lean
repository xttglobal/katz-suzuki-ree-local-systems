/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenModuleLocalization
public import Ladic.CoefficientOpenAdjunction
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

@[expose] public section

/-! # Continuous-coefficient boundary sequence

On pro-etale open immersions, module extension is fully faithful,
restriction is exact, and the counit is mono. Its cokernel defines an
additive boundary functor and a functorial short exact sequence. Restriction
annihilates this quotient. The sequence gives a distinguished triangle for
module sheaves embedded in their derived category. The closed-complement
identification and localization for arbitrary complexes are separate work;
see Bhatt--Scholze 6.1.11--6.1.12 and Stacks 61.26.5.
-/

open CategoryTheory Limits Opposite Pretriangulated AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped ZeroObject
universe u w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X Y : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (j : Y ⟶ X) [IsOpenImmersion j]

instance largeCoefficientOpenExtensionAdjunction_unit_isIso :
    IsIso (largeCoefficientOpenExtensionAdjunction K j).unit := by
  haveI (F : SheafOfModules.{u + 1} (largeCoefficientRing Y K)) :
      IsIso ((largeCoefficientOpenExtensionAdjunction K j).unit.app F) := by
    unfold largeCoefficientOpenExtensionAdjunction
    rw [Adjunction.comp_unit_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

noncomputable def largeCoefficientOpenExtension_fullyFaithful :
    (largeCoefficientOpenExtension K j).FullyFaithful :=
  (largeCoefficientOpenExtensionAdjunction K j).fullyFaithfulLOfIsIsoUnit

instance largeCoefficientOpenExtensionAdjunction_counit_mono
    (F : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    Mono ((largeCoefficientOpenExtensionAdjunction K j).counit.app F) := by
  unfold largeCoefficientOpenExtensionAdjunction
  rw [Adjunction.comp_counit_app]
  let e := proetaleSliceModuleEquivalence.{u,u + 1,u + 1} (ProEt.mk j) (ULift.{u + 1} K)
  let L := openExtensionModuleSheafFunctor.{u + 1,u,u + 1,u + 1}
    (ProEt.mk j) (proetaleOpen_isSubterminal j) (largeCoefficientRing X K)
  let M := (SheafOfModules.overFunctor (largeCoefficientRing X K) (ProEt.mk j)).obj F
  let i := L.mapIso (e.unitIso.symm.app M)
  haveI := openExtensionModuleSheafAdjunction_counit_mono.{u + 1,u,u + 1,u + 1}
    (ProEt.mk j) (proetaleOpen_isSubterminal j) (largeCoefficientRing X K) F
  change Mono (i.hom ≫ (openExtensionModuleSheafAdjunction.{u + 1,u,u + 1,u + 1}
    (ProEt.mk j) (proetaleOpen_isSubterminal j) (largeCoefficientRing X K)).counit.app F)
  haveI : Mono i.hom := ⟨fun {Z} g h hh => by
    have he := congrArg (fun q => q ≫ i.inv) hh
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using he⟩
  exact mono_comp _ _

instance largeCoefficientOpenExtension_full : (largeCoefficientOpenExtension K j).Full :=
  (largeCoefficientOpenExtension_fullyFaithful K j).full
instance largeCoefficientOpenExtension_faithful : (largeCoefficientOpenExtension K j).Faithful :=
  (largeCoefficientOpenExtension_fullyFaithful K j).faithful

instance largeCoefficientOpenRestriction_additive :
    (largeCoefficientOpenRestriction K j).Additive where
  map_add := by intros; rfl

instance largeCoefficientOpenRestriction_isRightAdjoint :
    (largeCoefficientOpenRestriction K j).IsRightAdjoint :=
  (largeCoefficientOpenExtensionAdjunction K j).isRightAdjoint

instance largeCoefficientOpenRestriction_preservesFiniteColimits :
    PreservesFiniteColimits (largeCoefficientOpenRestriction K j) := by
  haveI : (SheafOfModules.overFunctor (largeCoefficientRing X K) (ProEt.mk j)).IsLeftAdjoint := by
    unfold SheafOfModules.overFunctor
    infer_instance
  unfold largeCoefficientOpenRestriction
  exact comp_preservesFiniteColimits _ _

instance largeCoefficientOpenRestriction_preservesHomology :
    (largeCoefficientOpenRestriction K j).PreservesHomology := by infer_instance

instance largeCoefficientOpenRestriction_counit_isIso
    (F : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    IsIso ((largeCoefficientOpenRestriction K j).map
      ((largeCoefficientOpenExtensionAdjunction K j).counit.app F)) :=
  NatIso.isIso_app_of_isIso (Functor.whiskerRight
    (largeCoefficientOpenExtensionAdjunction K j).counit (largeCoefficientOpenRestriction K j)) F

/-- The cokernel of the canonical extension-restriction counit.
Its comparison with a closed-complement pushforward is a separate theorem. -/
noncomputable def largeCoefficientOpenBoundaryFunctor :
    SheafOfModules.{u + 1} (largeCoefficientRing X K) ⥤ SheafOfModules.{u + 1} (largeCoefficientRing X K) where
  obj F := cokernel ((largeCoefficientOpenExtensionAdjunction K j).counit.app F)
  map {F G} α := cokernel.map _ _
    ((largeCoefficientOpenExtension K j).map ((largeCoefficientOpenRestriction K j).map α)) α
    ((largeCoefficientOpenExtensionAdjunction K j).counit.naturality α).symm
  map_id F := by simp
  map_comp {F G H} α β := by
    apply (cancel_epi (cokernel.π ((largeCoefficientOpenExtensionAdjunction K j).counit.app F))).mp
    simp

instance largeCoefficientOpenBoundaryFunctor_additive :
    (largeCoefficientOpenBoundaryFunctor K j).Additive where
  map_add {F G} α β := by
    apply (cancel_epi (cokernel.π ((largeCoefficientOpenExtensionAdjunction K j).counit.app F))).mp
    simp [largeCoefficientOpenBoundaryFunctor, Preadditive.comp_add, Preadditive.add_comp]

noncomputable def largeCoefficientOpenBoundaryProjection :
    𝟭 (SheafOfModules.{u + 1} (largeCoefficientRing X K)) ⟶ largeCoefficientOpenBoundaryFunctor K j where
  app F := cokernel.π ((largeCoefficientOpenExtensionAdjunction K j).counit.app F)
  naturality {F G} α := by simp [largeCoefficientOpenBoundaryFunctor]

noncomputable def largeCoefficientOpenBoundarySequence
    (F : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    ShortComplex (SheafOfModules.{u + 1} (largeCoefficientRing X K)) :=
  ShortComplex.cokernelSequence ((largeCoefficientOpenExtensionAdjunction K j).counit.app F)

theorem largeCoefficientOpenBoundarySequence_shortExact
    (F : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    (largeCoefficientOpenBoundarySequence K j F).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := by dsimp [largeCoefficientOpenBoundarySequence]; infer_instance
  epi_g := by dsimp [largeCoefficientOpenBoundarySequence]; infer_instance

noncomputable def largeCoefficientOpenBoundarySequenceMap
    {F G : SheafOfModules.{u + 1} (largeCoefficientRing X K)} (α : F ⟶ G) :
    largeCoefficientOpenBoundarySequence K j F ⟶ largeCoefficientOpenBoundarySequence K j G where
  τ₁ := (largeCoefficientOpenExtension K j).map ((largeCoefficientOpenRestriction K j).map α)
  τ₂ := α
  τ₃ := (largeCoefficientOpenBoundaryFunctor K j).map α
  comm₁₂ := (largeCoefficientOpenExtensionAdjunction K j).counit.naturality α
  comm₂₃ := (largeCoefficientOpenBoundaryProjection K j).naturality α

/-- The constructed boundary quotient restricts to zero on the open subscheme. -/
theorem largeCoefficientOpenBoundary_restrict_isZero
    (F : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    IsZero ((largeCoefficientOpenRestriction K j).obj ((largeCoefficientOpenBoundaryFunctor K j).obj F)) := by
  let R := largeCoefficientOpenRestriction K j
  let ε := (largeCoefficientOpenExtensionAdjunction K j).counit.app F
  have hz : R.map (cokernel.π ε) = 0 := by
    apply zero_of_epi_comp (R.map ε)
    rw [← R.map_comp, cokernel.condition, R.map_zero]
  exact IsZero.of_epi_eq_zero (R.map (cokernel.π ε)) hz

section Derived
variable [HasDerivedCategory.{w} (SheafOfModules.{u + 1} (largeCoefficientRing X K))]

noncomputable def largeCoefficientOpenBoundaryTriangle
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    Triangle (DerivedCategory (SheafOfModules.{u + 1} (largeCoefficientRing X K))) :=
  (largeCoefficientOpenBoundarySequence_shortExact K j M).singleTriangle

theorem largeCoefficientOpenBoundaryTriangle_distinguished
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    largeCoefficientOpenBoundaryTriangle K j M ∈ distTriang _ :=
  (largeCoefficientOpenBoundarySequence_shortExact K j M).singleTriangle_distinguished

end Derived
end Ladic
