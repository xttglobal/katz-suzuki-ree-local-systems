/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleModuleUnit
public import Ladic.EtaleModuleLisse
public import Ladic.SliceRestrictionDirectImage
public import Ladic.ModuleLocalIso

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u₁ v₁ u₂ v₂ u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
section General
variable {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C]
  {D : Type u₂} [Category.{v₂} D] [HasFiniteLimits D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} [PreservesFiniteLimits F] [F.IsContinuous J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)

instance coefficientOver_isIso [IsIso φ] (U : C) : IsIso (coefficientOver φ U) := by
  haveI : IsIso ((sheafToPresheaf (J.over U) RingCat.{u}).map (coefficientOver φ U)) := by
    change IsIso (Functor.whiskerLeft (Over.forget U).op φ.hom)
    infer_instance
  exact isIso_of_reflects_iso _ (sheafToPresheaf (J.over U) RingCat.{u})

variable [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]

/-- The restriction mate identifies the adjunction unit locally. -/
theorem moduleAdjunctionUnit_over_isIso (U : C)
    [(SheafOfModules.pushforward.{u} (coefficientOver φ U)).IsRightAdjoint]
    (M : SheafOfModules.{u} S)
    [IsIso ((SheafOfModules.pullbackPushforwardAdjunction (coefficientOver φ U)).unit.app (M.over U))] :
    IsIso (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M).over U) := by
  let A := SheafOfModules.pullbackPushforwardAdjunction φ
  let B := SheafOfModules.pullbackPushforwardAdjunction (coefficientOver φ U)
  let e := (pullbackRestrictionIso φ U).app M
  let k : M.over U ⟶ (SheafOfModules.pushforward (coefficientOver φ U)).obj
      (((SheafOfModules.pullback φ).obj M).over (F.obj U)) := (A.unit.app M).over U ≫
    (pushforwardRestrictionIso φ U).hom.app ((SheafOfModules.pullback φ).obj M)
  have h := pullbackRestrictionIso_mate φ U M ((SheafOfModules.pullback φ).obj M) (𝟙 _)
  rw [Adjunction.homEquiv_id] at h
  change 𝟙 _ = e.hom ≫ (B.homEquiv _ _).symm k at h
  have he : (B.homEquiv _ _).symm k = e.inv := by
    apply (cancel_epi e.hom).mp
    exact h.symm.trans e.hom_inv_id.symm
  have hk : k = B.homEquiv (M.over U) (((SheafOfModules.pullback φ).obj M).over (F.obj U)) e.inv :=
    (Equiv.apply_symm_apply (B.homEquiv _ _) k).symm.trans
      (congrArg (B.homEquiv _ _) he)
  haveI : IsIso k := by
    rw [hk, Adjunction.homEquiv_unit]
    infer_instance
  exact IsIso.of_isIso_comp_right ((A.unit.app M).over U)
    ((pushforwardRestrictionIso φ U).hom.app ((SheafOfModules.pullback φ).obj M))
end General

section Free
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  [F.IsContinuous J K] [F.Final] {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R) [IsIso φ]
  [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]

theorem moduleAdjunctionUnit_isIso_of_iso_finiteFree
    (M : SheafOfModules.{u} S) (r : ℕ) (e : M ≅ finiteFree S r) :
    IsIso ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M) := by
  haveI := moduleAdjunctionUnit_finiteFree_isIso φ r
  exact IsIso.of_isIso_fac_right
    ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.naturality e.hom).symm
end Free

variable (X : Scheme.{u}) (K : Type (u + 1)) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [DiscreteTopology K]

/-- The adjunction unit is an isomorphism for every classical lisse sheaf. -/
theorem etaleModuleAdjunctionUnit_lisse_isIso
    (M : SheafOfModules.{u + 1} (etaleCoefficientRing X K)) (r : ℕ)
    (hM : IsEtaleLisseOfRank X K M r) : IsIso ((etaleModuleAdjunction X K).unit.app M) := by
  obtain ⟨I, U, hU, ht⟩ := hM
  apply module_isIso_of_coversTop hU
  intro i
  obtain ⟨e⟩ := ht i
  haveI := moduleAdjunctionUnit_isIso_of_iso_finiteFree
    (coefficientOver (etaleCoefficientMap X K) (U i)) (M.over (U i)) r e
  exact moduleAdjunctionUnit_over_isIso (etaleCoefficientMap X K) (U i) M

end Ladic
