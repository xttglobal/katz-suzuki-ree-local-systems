/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeProperSemilinearAlgebra
import ReeGeometryInertia

/-! The affine Fourier symmetry extends to the Laurent overlap. There it
sends the reciprocal coordinate to ξ⁻¹u and the integral cubic generator
to ξ⁻ʳv, exactly as on the two charts of the proper model. -/
noncomputable section
namespace Ree.ProperSemilinear
open Polynomial AlgebraicGeometry Ladic Ree.InfinityChart Ree.LaurentTower
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

variable {K : Type} [Field K] [CharP K 3] (n : ℕ) (s : K)
local notation "A" => QuadraticLocalCurveAlgebra n s
local notation "O" => OverlapAlgebra n s
local notation "B" => CoordinateAlgebra n s
local notation "x" => quadraticLocalCurveX n s
local notation "y" => quadraticLocalCurveY n s
local notation "u" => infinityU n s
local notation "v" => infinityV n s

structure CoordinateAction (K R : Type) [Field K] [CommRing R] [Algebra K R] (first second : R) where
  σ : K ≃+* K
  ξ : Kˣ
  a : R ≃+* R
  constants (t : K) : a (algebraMap K R t) = algebraMap K R (σ t)
  abscissa : a first = algebraMap K R (ξ : K) * first
  ordinate : a second = second

abbrev AffineAction := CoordinateAction K A x y

namespace AffineAction
variable {n s} (t : AffineAction n s)

def inverse : AffineAction n s where
  σ := t.σ.symm
  ξ := Units.map t.σ.symm.toMonoidHom t.ξ⁻¹
  a := t.a.symm
  constants k := t.a.injective (by rw [t.a.apply_symm_apply,t.constants,t.σ.apply_symm_apply])
  abscissa := by
    apply t.a.injective
    rw [t.a.apply_symm_apply, map_mul, t.constants,t.abscissa]
    change x = algebraMap K A (t.σ (t.σ.symm (t.ξ⁻¹ : Kˣ))) * (algebraMap K A t.ξ * x)
    rw [t.σ.apply_symm_apply,← mul_assoc,← map_mul]
    simp
  ordinate := t.a.injective (by rw [t.a.apply_symm_apply,t.ordinate])

def overlapAction : O ≃+* O := by
  letI := (affineOverlapMap n s).toAlgebra
  letI : IsLocalization.Away x O := affineOverlapMap_localization n s
  have h : Associated x (t.a x) := by
    rw [t.abscissa]
    exact (associated_unit_mul_left _ _ (t.ξ.isUnit.map (algebraMap K A))).symm
  exact awayEquiv x t.a h

theorem overlapAction_affine (b : A) :
    t.overlapAction (affineToOverlapAlg n s b) = affineToOverlapAlg n s (t.a b) := by
  letI := (affineOverlapMap n s).toAlgebra
  letI : IsLocalization.Away x O := affineOverlapMap_localization n s
  have h : Associated x (t.a x) := by
    rw [t.abscissa]
    exact (associated_unit_mul_left _ _ (t.ξ.isUnit.map (algebraMap K A))).symm
  exact awayEquiv_algebraMap x t.a h b

theorem overlap_inverse : t.inverse.overlapAction = t.overlapAction.symm := by
  apply RingEquiv.toRingHom_injective
  letI := (affineOverlapMap n s).toAlgebra
  letI : IsLocalization.Away x O := affineOverlapMap_localization n s
  apply IsLocalization.ringHom_ext (Submonoid.powers x)
  apply RingHom.ext
  intro b
  change t.inverse.overlapAction (affineToOverlapAlg n s b) = t.overlapAction.symm (affineToOverlapAlg n s b)
  rw [overlapAction_affine]
  apply t.overlapAction.injective
  rw [t.overlapAction.apply_symm_apply,overlapAction_affine]
  exact congrArg (affineToOverlapAlg n s) (t.a.apply_symm_apply b)

theorem overlap_constants (k : K) :
    t.overlapAction (algebraMap K O k) = algebraMap K O (t.σ k) := by
  rw [← (affineToOverlapAlg n s).commutes, t.overlapAction_affine,t.constants,AlgHom.commutes]

variable (hs : s ≠ 0)
local notation "f" => affineToOverlapAlg n s
local notation "g" => infinityToOverlapAlg n s hs

theorem overlap_u : t.overlapAction (g u) = algebraMap K O (↑t.ξ⁻¹ : K) * g u := by
  let X₀ := f x
  let k := algebraMap K O (t.ξ : K)
  let k' := algebraMap K O (↑t.ξ⁻¹ : K)
  have hx : t.overlapAction X₀ = k * X₀ := by
    rw [t.overlapAction_affine,t.abscissa,map_mul,AlgHom.commutes]
  have ku : k' * k = 1 := by dsimp [k,k']; rw [← map_mul]; simp
  have hux : g u * X₀ = 1 := overlap_coordinate_inverse n s hs
  have U : IsUnit (k * X₀) :=
    (t.ξ.isUnit.map (algebraMap K O)).mul (isUnit_iff_exists_inv'.mpr ⟨g u,hux⟩)
  apply U.mul_right_cancel
  calc
    t.overlapAction (g u) * (k * X₀) = 1 := by rw [← hx,← map_mul,hux,map_one]
    _ = (k' * k) * (g u * X₀) := by rw [ku,hux,one_mul]
    _ = k' * g u * (k * X₀) := by ring

theorem overlap_v :
    t.overlapAction (g v) = algebraMap K O ((↑t.ξ⁻¹ : K) ^ scaleExponent n) * g v := by
  rw [overlap_coordinate_scaling n s hs,map_mul,map_pow,t.overlap_u hs,t.overlapAction_affine,t.ordinate,
    mul_pow,map_pow,mul_assoc]

theorem preservesInfinityRange (b : B) : t.overlapAction (g b) ∈ (g).toRingHom.range := by
  apply adjoinRoot_image_mem (equation n s) (t.overlapAction.toRingHom.comp (g).toRingHom) (g).toRingHom.range
  · intro k
    change t.overlapAction (g (algebraMap K B k)) ∈ _
    rw [AlgHom.commutes,t.overlap_constants]
    exact ⟨algebraMap K B (t.σ k),(g).commutes _⟩
  · change t.overlapAction (g u) ∈ _
    rw [t.overlap_u hs]
    exact ⟨algebraMap K B (↑t.ξ⁻¹ : K) * u,by rw [map_mul]; exact congrArg₂ (· * ·) ((g).commutes _) rfl⟩
  · change t.overlapAction (g v) ∈ _
    rw [t.overlap_v hs]
    exact ⟨algebraMap K B ((↑t.ξ⁻¹ : K) ^ scaleExponent n) * v,by rw [map_mul]; exact congrArg₂ (· * ·) ((g).commutes _) rfl⟩

end AffineAction
end Ree.ProperSemilinear
