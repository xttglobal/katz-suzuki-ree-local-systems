/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossBorelAffineAction
public import Ree.GrossAffineComplement
public import Ree.GrossFixedLocusConjugation

/-! The Weyl translate of the marked point lies in the zero fiber of the
complementary Borel normalization chart. It is detected by its tame
stabilizer, without assuming an equation presentation for the normalization. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Polynomial

theorem infinity_parameter_zero_same_fiber (n : ℕ) (p q : infinityChart n)
    (hp : infinityParameter n ∈ p.asIdeal) (hq : infinityParameter n ∈ q.asIdeal) :
    infinityCoverMap n p = infinityCoverMap n q := by
  let e := Ladic.RationalInversion.polynomialEquiv (LaurentTower.Constants n)
  have hz (r : infinityChart n) (hr : infinityParameter n ∈ r.asIdeal) :
      PrimeSpectrum.comap e.toRingHom (infinityCoverMap n r) = ⟨(basePrime n).asIdeal, (basePrime n).isPrime⟩ := by
    apply PrimeSpectrum.ext
    apply Eq.symm
    apply (basePrime n).isMaximal.eq_of_le (PrimeSpectrum.isPrime _).ne_top
    exact (Ideal.span_singleton_le_iff_mem _).mpr hr
  apply PrimeSpectrum.comap_injective_of_surjective e.toRingHom e.surjective
  exact (hz p hp).trans (hz q hq).symm

theorem weylMarkedGeometricPoint_tame_fixed (n : ℕ) (z : (ReeField n)ˣ) :
    (markedGeometricPoint n ≫ (matrixCurveAction n ⟨reeWeylGL n, reeWeyl_mem n⟩).hom) ≫
      (matrixCurveAction n (matrixGroupBorel n (borelTame n z))).hom =
        markedGeometricPoint n ≫ (matrixCurveAction n ⟨reeWeylGL n, reeWeyl_mem n⟩).hom := by
  have hw : matrixGroupBorel n (borelTame n z) * ⟨reeWeylGL n, reeWeyl_mem n⟩ =
      ⟨reeWeylGL n, reeWeyl_mem n⟩ * matrixGroupBorel n (borelTame n z⁻¹) := by
    apply Subtype.ext
    change klmBorelGL n (borelTame n z) * reeWeylGL n =
      reeWeylGL n * klmBorelGL n (borelTame n z⁻¹)
    rw [klmBorelGL_tame, klmBorelGL_tame, klmTame_weyl]
  rw [Category.assoc, matrixCurveAction_comp, hw, ← matrixCurveAction_comp,
    ← Category.assoc, matrixCurveAction_borel_fixes_markedGeometricPoint]

theorem weylMarkedPoint_infinity_zero (n : ℕ) :
    ∃ p : infinityChart n, infinityToGlued n p =
        (matrixCurveAction n ⟨reeWeylGL n, reeWeyl_mem n⟩).hom (markedPoint n) ∧
      infinityParameter n ∈ p.asIdeal := by
  let w : ReeMatrixGroup n := ⟨reeWeylGL n, reeWeyl_mem n⟩
  let f : constantsScheme n ⟶ gluedScheme n :=
    markedGeometricPoint n ≫ (matrixCurveAction n w).hom
  have hr : Set.range f ⊆ Set.range (infinityToGlued n) := by
    rintro _ ⟨x, rfl⟩
    change (matrixCurveAction n w).hom (markedGeometricPoint n x) ∈ _
    rw [markedGeometricPoint_value]
    exact ne_marked_mem_infinity_chart n _ (matrixCurveAction_weyl_moves_markedPoint n)
  let p := IsOpenImmersion.lift (infinityToGlued n) f hr
  have hp : p ≫ infinityToGlued n = f := IsOpenImmersion.lift_fac _ _ _
  let z : constantsScheme n := IsLocalRing.closedPoint (LaurentTower.Constants n)
  refine ⟨p z, ?_, ?_⟩
  · exact (congrArg (fun k : constantsScheme n ⟶ gluedScheme n => k z) hp).trans
      (congrArg (matrixCurveAction n w).hom (markedGeometricPoint_value n z))
  · have hb : borelTame n (-1) ≠ 1 := by
      intro he
      have h := congrArg (fun b : BorelGroup n => b.right.val) he
      letI : Fact (2 < 3) := ⟨by decide⟩
      exact CharP.neg_one_ne_one (ReeField n) 3 h
    apply infinityBorel_fixed_fieldPoint_parameter_zero n (borelTame n (-1)) hb p ?_ z
    exact (congrArg (fun k : constantsScheme n ⟶ gluedScheme n =>
      k ≫ (matrixCurveAction n (matrixGroupBorel n (borelTame n (-1)))).hom) hp).trans
        ((weylMarkedGeometricPoint_tame_fixed n (-1)).trans hp.symm)

end Ree.RationalEquationField
