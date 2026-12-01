/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossWildFixedLocus

/-! Transport of the scheme-theoretic equalizers under conjugation, and
inclusion of fixed loci under powers. No converse from topological
fixedness to scheme-theoretic fixedness is used. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem matrixCurveAction_comp (n : ℕ) (g h : ReeMatrixGroup n) :
    (matrixCurveAction n g).hom ≫ (matrixCurveAction n h).hom =
      (matrixCurveAction n (h * g)).hom := by
  rw [map_mul]
  rfl

theorem reeFixedLocus_conjugate_mem (n : ℕ) (c g : ReeMatrixGroup n)
    (x : gluedScheme n) (hx : x ∈ reeFixedLocus n g) :
    (matrixCurveAction n c).hom x ∈ reeFixedLocus n (c * g * c⁻¹) := by
  obtain ⟨w, rfl⟩ := hx
  let i := reeFixedInclusion n g
  have hc : (matrixCurveAction n c).hom ≫ (matrixCurveAction n (c * g * c⁻¹)).hom =
      (matrixCurveAction n g).hom ≫ (matrixCurveAction n c).hom := by
    rw [matrixCurveAction_comp, matrixCurveAction_comp]
    congr 2
    group
  have hi : i ≫ (matrixCurveAction n g).hom = i := by
    exact (equalizer.condition (matrixCurveAction n g).hom (𝟙 (gluedScheme n))).trans
      (Category.comp_id i)
  have he : (i ≫ (matrixCurveAction n c).hom) ≫
      (matrixCurveAction n (c * g * c⁻¹)).hom =
        (i ≫ (matrixCurveAction n c).hom) ≫ 𝟙 (gluedScheme n) := by
    rw [Category.assoc, hc, ← Category.assoc, hi, Category.comp_id]
  refine ⟨(equalizer.lift (i ≫ (matrixCurveAction n c).hom) he) w, ?_⟩
  exact congrArg (fun k : reeFixedScheme n g ⟶ gluedScheme n => k w)
    (equalizer.lift_ι (i ≫ (matrixCurveAction n c).hom) he)

theorem reeFixedLocus_conjugate (n : ℕ) (c g : ReeMatrixGroup n) :
    reeFixedLocus n (c * g * c⁻¹) =
      (matrixCurveAction n c).hom '' reeFixedLocus n g := by
  apply Set.Subset.antisymm
  · intro x hx
    have he : c⁻¹ * (c * g * c⁻¹) * (c⁻¹)⁻¹ = g := by group
    have hy := reeFixedLocus_conjugate_mem n c⁻¹ (c * g * c⁻¹) x hx
    rw [he] at hy
    refine ⟨(matrixCurveAction n c⁻¹).hom x, hy, ?_⟩
    rw [← matrixCurveAction_mul_apply, mul_inv_cancel, map_one]
    rfl
  · rintro _ ⟨x, hx, rfl⟩
    exact reeFixedLocus_conjugate_mem n c g x hx

theorem reeFixedLocus_subset_pow (n : ℕ) (g : ReeMatrixGroup n) (k : ℕ) :
    reeFixedLocus n g ⊆ reeFixedLocus n (g ^ k) := by
  let i := reeFixedInclusion n g
  have hi : i ≫ (matrixCurveAction n g).hom = i :=
    (equalizer.condition (matrixCurveAction n g).hom (𝟙 (gluedScheme n))).trans
      (Category.comp_id i)
  have hk : i ≫ (matrixCurveAction n (g ^ k)).hom = i := by
    induction k with
    | zero =>
      rw [pow_zero, map_one]
      exact Category.comp_id i
    | succ k ih =>
      rw [pow_succ, ← matrixCurveAction_comp, ← Category.assoc, hi, ih]
  rintro _ ⟨w, rfl⟩
  have he : i ≫ (matrixCurveAction n (g ^ k)).hom = i ≫ 𝟙 (gluedScheme n) :=
    hk.trans (Category.comp_id i).symm
  refine ⟨(equalizer.lift i he) w, ?_⟩
  exact congrArg (fun t : reeFixedScheme n g ⟶ gluedScheme n => t w)
    (equalizer.lift_ι i he)

end Ree.RationalEquationField
