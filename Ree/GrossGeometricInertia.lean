/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossWildBranch

/-! The stabilizer of a field-valued point of the Ree curve has order
prime to 3 away from the marked quotient point. This isolates all wild
geometric inertia. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

def reeGeometricStabilizer (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n) : Subgroup (ReeMatrixGroup n) where
  carrier := {g | p ≫ (matrixCurveAction n g).hom = p}
  one_mem' := by
    change p ≫ (matrixCurveAction n 1).hom = p
    rw [map_one]
    exact Category.comp_id p
  mul_mem' := by
    intro g h hg hh
    change p ≫ (matrixCurveAction n (g * h)).hom = p
    rw [← matrixCurveAction_comp, ← Category.assoc, hh, hg]
  inv_mem' := by
    intro g hg
    have he := congrArg (fun k => k ≫ (matrixCurveAction n g⁻¹).hom) hg
    rw [Category.assoc, matrixCurveAction_comp, inv_mul_cancel, map_one] at he
    exact he.symm.trans (Category.comp_id p)

theorem reeGeometricStabilizer_mem_fixedLocus (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n) (g : reeGeometricStabilizer n p)
    (z : Spec (.of K)) : p z ∈ reeFixedLocus n (g : ReeMatrixGroup n) := by
  have he : p ≫ (matrixCurveAction n (g : ReeMatrixGroup n)).hom =
      p ≫ 𝟙 (gluedScheme n) := g.property.trans (Category.comp_id p).symm
  refine ⟨(equalizer.lift p he) z, ?_⟩
  exact congrArg (fun t : Spec (.of K) ⟶ gluedScheme n => t z) (equalizer.lift_ι p he)

theorem reeGeometricStabilizer_coprime_three (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠
      reeQuotientCurve n (markedPoint n)) :
    (Nat.card (reeGeometricStabilizer n p)).Coprime 3 := by
  apply Nat.Coprime.symm
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := reeGeometricStabilizer n p) 3 hd
  have ho : 3 ∣ orderOf (g : ReeMatrixGroup n) := by
    rw [Subgroup.orderOf_coe, hg]
  have hmem := reeWildOrder_fixedLocus_quotient_image_subset n (g : ReeMatrixGroup n) ho
    (Set.mem_image_of_mem (reeQuotientCurve n)
      (reeGeometricStabilizer_mem_fixedLocus n p g (IsLocalRing.closedPoint K)))
  exact hx (Set.mem_singleton_iff.mp hmem)

end Ree.RationalEquationField
