/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperInfinityNormDegree
import Ladic.QuadraticASProperPicardKernelExhaustion
import Ladic.QuadraticASProperCoefficientHOneReflection
import Ladic.AdditiveTorsionTateEquiv

/- Degree-zero proper Picard equals the elliptic point group. Restriction
is proved bijective using the full infinity kernel and the computed
infinity degree. Finite torsion and the coefficient H1 inverse limit then
identify with elliptic torsion. -/
noncomputable section
namespace Ladic.GaussianProper
open CategoryTheory AlgebraicGeometry
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

def degreeZeroPicard : AddSubgroup (NativeGeometricPicard (curve (K := K))) :=
  (normDegree (K := K)).ker

def degreeZeroRestriction : degreeZeroPicard (K := K) →+
    Additive (ClassGroup (AffineAlgebra K)) :=
  (picardRestriction (K := K)).comp (degreeZeroPicard (K := K)).subtype

theorem degreeZeroRestriction_injective : Function.Injective (degreeZeroRestriction (K := K)) := by
  intro x y hxy
  have hr : picardRestriction (x.val - y.val) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hxy
  obtain ⟨k, hk⟩ := picardKernel_integer_class (x.val - y.val) hr
  have hx : normDegree x.val = 0 := x.property
  have hy : normDegree y.val = 0 := y.property
  have hd : normDegree (x.val - y.val) = 0 := by rw [map_sub, hx, hy, sub_self]
  have hh : k • (-1 : ℤ) = 0 := by
    have h := (congrArg (normDegree (K := K)) hk).symm.trans hd
    simpa only [map_zsmul, normDegree_infinity] using h
  have hk0 : k = 0 := by simpa only [zsmul_eq_mul, Int.cast_id, mul_neg_one, neg_eq_zero] using hh
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact hk.trans (by rw [hk0, zero_zsmul])

theorem degreeZeroRestriction_surjective : Function.Surjective (degreeZeroRestriction (K := K)) := by
  intro y
  obtain ⟨x, hx⟩ := picardRestriction_surjective (K := K) y
  let b := nativeGeometricPicardMk (curve (K := K)) (infinityLine (K := K))
  have hb : picardRestriction b = 0 :=
    (picardRestriction_zero_iff b).mpr infinityLine_affine_zero
  have hd : normDegree (x + normDegree x • b) = 0 := by
    rw [map_add, map_zsmul]
    rw [show normDegree b = -1 from normDegree_infinity]
    simp only [zsmul_eq_mul, Int.cast_id, mul_neg_one, add_neg_cancel]
  refine ⟨⟨x + normDegree x • b, hd⟩, ?_⟩
  change picardRestriction (x + normDegree x • b) = y
  rw [map_add, map_zsmul, hb, smul_zero, add_zero, hx]

def degreeZeroAffineClassEquiv : degreeZeroPicard (K := K) ≃+
    Additive (ClassGroup (AffineAlgebra K)) :=
  AddEquiv.ofBijective degreeZeroRestriction
    ⟨degreeZeroRestriction_injective, degreeZeroRestriction_surjective⟩

variable [IsAlgClosed K]

def degreeZeroEllipticEquiv : degreeZeroPicard (K := K) ≃+
    (quadraticASWeierstrass K).toAffine.Point :=
  (degreeZeroAffineClassEquiv (K := K)).trans (ellipticAffineClassEquiv (K := K)).symm

def ellipticPicardRestriction : NativeGeometricPicard (curve (K := K)) →+
    (quadraticASWeierstrass K).toAffine.Point :=
  (ellipticAffineClassEquiv (K := K)).symm.toAddMonoidHom.comp picardRestriction

theorem normDegree_torsion_zero (d : ℕ) (hd : 0 < d)
    (x : NativeGeometricPicard (curve (K := K))) (hx : d • x = 0) : normDegree x = 0 := by
  have h : d • normDegree x = 0 :=
    (map_nsmul (normDegree (K := K)) d x).symm.trans
      ((congrArg (normDegree (K := K)) hx).trans (map_zero _))
  have hm : (d : ℤ) * normDegree x = 0 := by simpa only [nsmul_eq_mul] using h
  exact (mul_eq_zero.mp hm).resolve_left (by exact_mod_cast Nat.ne_of_gt hd)

def properPicardTorsionDegreeZeroEquiv (d : ℕ) (hd : 0 < d) :
    additiveTorsionSubgroup (NativeGeometricPicard (curve (K := K))) d ≃+
      additiveTorsionSubgroup (degreeZeroPicard (K := K)) d where
  toFun x := ⟨⟨x.val, normDegree_torsion_zero d hd x.val x.property⟩,
    Subtype.ext x.property⟩
  invFun x := ⟨x.val.val, congrArg Subtype.val x.property⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext (Subtype.ext rfl)
  map_add' x y := Subtype.ext (Subtype.ext rfl)

def properPicardEllipticTorsionEquiv (d : ℕ) (hd : 0 < d) :
    additiveTorsionSubgroup (NativeGeometricPicard (curve (K := K))) d ≃+
      additiveTorsionSubgroup ((quadraticASWeierstrass K).toAffine.Point) d :=
  (properPicardTorsionDegreeZeroEquiv d hd).trans
    (additiveTorsionEquiv (degreeZeroEllipticEquiv (K := K)) d)

theorem properPicardEllipticTorsionEquiv_coordinate (d : ℕ) (hd : 0 < d)
    (x : additiveTorsionSubgroup (NativeGeometricPicard (curve (K := K))) d) :
    (properPicardEllipticTorsionEquiv d hd x).val = ellipticPicardRestriction x.val := rfl

variable (ℓ : ℕ) [Fact ℓ.Prime] (hunit : IsUnit (ℓ : K))

def coefficientHOneEllipticTorsionEquiv (r : ℕ) :
    proetaleConstantCyclicCohomologyGroup (curve (K := K)) (ℓ ^ r) 1 ≃+
      additiveTorsionSubgroup ((quadraticASWeierstrass K).toAffine.Point) (ℓ ^ r) :=
  (compatibleKummerPicardTorsionEquiv ℓ hunit r).trans
    (properPicardEllipticTorsionEquiv (ℓ ^ r) (pow_pos (Fact.out : ℓ.Prime).pos r))

theorem coefficientHOneEllipticTorsionEquiv_transition (r : ℕ)
    (x : proetaleConstantCyclicCohomologyGroup (curve (K := K)) (ℓ ^ (r + 1)) 1) :
    coefficientHOneEllipticTorsionEquiv ℓ hunit r
      (constantCyclicHOneReduction (curve (K := K)) ℓ r x) =
        additiveTorsionTransition _ ℓ r (coefficientHOneEllipticTorsionEquiv ℓ hunit (r + 1) x) := by
  apply Subtype.ext
  change ellipticPicardRestriction
      (compatibleKummerPicardTorsionEquiv ℓ hunit r
        (constantCyclicHOneReduction (curve (K := K)) ℓ r x)).val =
    ℓ • ellipticPicardRestriction (compatibleKummerPicardTorsionEquiv ℓ hunit (r + 1) x).val
  exact (congrArg (fun y : additiveTorsionSubgroup
      (NativeGeometricPicard (curve (K := K))) (ℓ ^ r) => ellipticPicardRestriction y.val)
    (compatibleKummerPicardTorsionEquiv_transition ℓ hunit r x)).trans
      (map_nsmul ellipticPicardRestriction ℓ _)

def coefficientHOneEllipticTateLinearEquiv :
    (curve (K := K)).EllAdicCohomology ℓ 1 ≃ₗ[ℤ_[ℓ]]
      additiveTorsionTate ((quadraticASWeierstrass K).toAffine.Point) ℓ :=
  nativeFiniteCyclicHOneTateLinearEquiv (curve (K := K)) ℓ
    ((quadraticASWeierstrass K).toAffine.Point)
    (fun r => coefficientHOneEllipticTorsionEquiv ℓ hunit r)
    (fun r x => coefficientHOneEllipticTorsionEquiv_transition ℓ hunit r x)

end Ladic.GaussianProper
