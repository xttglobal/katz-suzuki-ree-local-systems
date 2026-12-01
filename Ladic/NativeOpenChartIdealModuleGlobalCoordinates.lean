/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.IdealSheafModule
import Ladic.EffectiveCartierDivisorData
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! Affine global sections of an ideal module restricted from an open
chart are the original ring ideal. The map retains the chart appIso and
Spec global-section ring isomorphism and is linear for the
moduleSpecGamma scalar action. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R : Type} [CommRing R] {X : Scheme}
variable (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
variable (D : X.IdealSheafData)

def nativeOpenChartIdealModuleGlobalCoefficient :
    (moduleSpecΓFunctor (R := CommRingCat.of R)).obj ((idealSheafModule D).restrict j) →ₗ[R] R where
  toFun s := (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    ((j.appIso ⊤).hom
      (show Γ(idealSheafModule D, j ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) from s).val)
  map_add' a b := by
    change (Scheme.ΓSpecIso (CommRingCat.of R)).hom
      ((j.appIso ⊤).hom (a.val + b.val)) = _
    simp only [map_add]
  map_smul' r s := by
    change (Scheme.ΓSpecIso (CommRingCat.of R)).hom
      ((j.appIso ⊤).hom
        ((show Γ(X, j ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) from
          (j.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) *
          (show Γ(X, j ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) from s.val))) = _
    rw [map_mul, map_mul]
    simp only [Iso.inv_hom_id_apply, RingHom.id_apply, smul_eq_mul]

theorem nativeOpenChartIdealModuleGlobalCoefficient_injective :
    Function.Injective (nativeOpenChartIdealModuleGlobalCoefficient j D) := by
  intro a b hab
  apply Subtype.ext
  apply (ConcreteCategory.bijective_of_isIso (j.appIso ⊤).hom).1
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).hom).1
  exact hab

variable (I : Ideal R) (hD : D.comap j = affineIdealSheaf (CommRingCat.of R) I)
include hD

theorem nativeOpenChartIdealModuleGlobalCoefficient_mem
    (s : (moduleSpecΓFunctor (R := CommRingCat.of R)).obj ((idealSheafModule D).restrict j)) :
    nativeOpenChartIdealModuleGlobalCoefficient j D s ∈ I := by
  let V : (Spec (CommRingCat.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let U : X.affineOpens := ⟨j ''ᵁ V, V.2.image_of_isOpenImmersion j⟩
  have he := congrArg (fun J : (Spec (CommRingCat.of R)).IdealSheafData => J.ideal V) hD
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, affineIdealSheaf_top] at he
  have hs : s.val ∈ D.ideal U := by
    rw [← D.ker_subschemeι_app U]
    exact s.property
  have ht : (j.appIso ⊤).hom s.val ∈
      I.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := by
    rw [← he]
    change (j.appIso ⊤).inv ((j.appIso ⊤).hom s.val) ∈ D.ideal U
    simpa only [Iso.hom_inv_id_apply] using hs
  exact (Ideal.symm_apply_mem_of_equiv_iff
    (f := (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm)).mpr ht

def nativeOpenChartIdealModuleGlobalEquiv :
    (moduleSpecΓFunctor (R := CommRingCat.of R)).obj ((idealSheafModule D).restrict j) ≃ₗ[R] I := by
  let φ := (nativeOpenChartIdealModuleGlobalCoefficient j D).codRestrict I
    (nativeOpenChartIdealModuleGlobalCoefficient_mem j D I hD)
  apply LinearEquiv.ofBijective φ
  constructor
  · intro a b hab
    exact nativeOpenChartIdealModuleGlobalCoefficient_injective j D (congrArg Subtype.val hab)
  · intro c
    let V : (Spec (CommRingCat.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    let U : X.affineOpens := ⟨j ''ᵁ V, V.2.image_of_isOpenImmersion j⟩
    have he := congrArg (fun J : (Spec (CommRingCat.of R)).IdealSheafData => J.ideal V) hD
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, affineIdealSheaf_top] at he
    have hc := Ideal.mem_map_of_mem (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c.property
    rw [← he] at hc
    have hk : (j.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of R)).inv c.val) ∈
        RingHom.ker (D.subschemeι.app U.1).hom := by
      rw [D.ker_subschemeι_app U]
      exact hc
    let s : (moduleSpecΓFunctor (R := CommRingCat.of R)).obj ((idealSheafModule D).restrict j) :=
      ⟨(j.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of R)).inv c.val), hk⟩
    refine ⟨s, Subtype.ext ?_⟩
    change (Scheme.ΓSpecIso (CommRingCat.of R)).hom ((j.appIso ⊤).hom
      ((j.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of R)).inv c.val))) = c.val
    simp only [Iso.inv_hom_id_apply]

end Ladic
