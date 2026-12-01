/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeProperSemilinearGluing

/-! The coordinate action on Katz's affine Fourier cover glues over its cubic
compactification. This proof constructs the automorphism at infinity explicitly. -/
noncomputable section
namespace Ree.LaurentTower
open Polynomial CategoryTheory AlgebraicGeometry Ladic Ree.InfinityChart Ree.ProperSemilinear
open Katz.GaussChartSpecialization
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

variable {K : Type} [Field K] [CharP K 3] (n : ℕ) (σ : K ≃+* K) (s η : Kˣ)
variable (hσ : σ (s : K) = ((η * s : Kˣ) : K)) (hη : η ^ (q n - 1) = 1)
local notation "A" => QuadraticLocalCurveAlgebra n (s : K)
local notation "Q" => originalGeometryQuadraticRingAction n σ s η hσ hη
local notation "j" => originalGeometryFibreOpen n (s : K) s.ne_zero
local notation "p" => gluedStructure n (s : K) s.ne_zero
local notation "act" => originalGeometryProductRingAction n σ s η hσ hη

def signedAffineAction : AffineAction n (s : K) where
  σ := σ
  ξ := η ^ (a n * ((e n - 1) / 2))
  a := Q
  constants c := by
    change Q ((algebraMap K[X] A) (C c)) = (algebraMap K[X] A) (C (σ c))
    rw [originalGeometryQuadraticRingAction_base,originalGeometryPolynomialAction_apply,Polynomial.map_C,C_comp]
    rfl
  abscissa := by
    change Q ((algebraMap K[X] A) X) = _
    rw [originalGeometryQuadraticRingAction_base,originalGeometryPolynomialAction_apply,Polynomial.map_X,X_comp,map_mul]
    rfl
  ordinate := originalGeometryQuadraticRingAction_cubicRoot n σ s η hσ hη

theorem originalGeometryInertiaCompactPair_native :
    ∃ b : CompactPairAut j,
      b.affine.hom = Spec.map (CommRingCat.ofHom (act).toRingHom) ∧
      b.proper.hom ≫ p = p ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
  let t := signedAffineAction n σ s η hσ hη
  let i := originalGeometryFibreAffineIso n (s : K) s.ne_zero
  let k := affineInclusion n (s : K) s.ne_zero
  have conj : (specIsoRing act).hom ≫ i.hom = i.hom ≫ (specIsoRing t.a).hom := by
    letI := quadraticCurveQuotientAlgebra n (s : K)
    let d := (originalLocalFourierProductCurveEquiv n (s : K) s.ne_zero).toRingEquiv
    change Spec.map (CommRingCat.ofHom (act).toRingHom) ≫ Spec.map (CommRingCat.ofHom d.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom d.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom (Q).toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change d.symm (Q (d (d.symm z))) = d.symm (Q z)
    rw [d.apply_symm_apply]
  refine ⟨⟨specIsoRing act,t.properAction s.ne_zero,?_⟩,rfl,t.properAction_over s.ne_zero⟩
  change (specIsoRing act).hom ≫ i.hom ≫ k = (i.hom ≫ k) ≫ (t.properAction s.ne_zero).hom
  rw [← Category.assoc,conj,Category.assoc,Category.assoc,t.properAction_affine]

end Ree.LaurentTower
