/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalReeFaithful
public import Ladic.SchemeFixedStalk

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry TopologicalSpace

/-- Fixing the marked point forces pullback to preserve its valuation ring. -/
theorem curveConstantAutomorphism_mem_markedRing (n : ℕ)
    (τ : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n)
    (hx : (curveConstantAutomorphism n τ).hom (markedPoint n) = markedPoint n)
    (z : embeddedField n) (hz : z ∈ valuationRing n) : τ z ∈ valuationRing n := by
  let t := (markedStalkEquiv n).symm ⟨z, hz⟩
  have ht : equationFunctionFieldEquiv n
      (algebraMap ((gluedScheme n).presheaf.stalk (markedPoint n))
        (gluedScheme n).functionField t) = z := by
    rw [markedStalk_to_functionField]
    change ((markedStalkEquiv n) ((markedStalkEquiv n).symm ⟨z, hz⟩)).val = z
    rw [RingEquiv.apply_symm_apply]
  obtain ⟨y, hy⟩ := Ladic.identifiedGeneric_fixedStalk_range (equationFunctionFieldEquiv n)
    (curveConstantAutomorphism n τ).hom
    (genericPoint_eq_of_isOpenImmersion (curveConstantAutomorphism n τ).hom)
    τ.toRingEquiv.toRingHom (curveConstantAutomorphism_generic n τ) (markedPoint n) hx t
  rw [ht, markedStalk_to_functionField] at hy
  change (markedStalkEquiv n y : embeddedField n) = τ z at hy
  rw [← hy]
  exact (markedStalkEquiv n y).property

theorem curveInvolution_moves_markedPoint (n : ℕ) :
    (curveInvolution n).hom (markedPoint n) ≠ markedPoint n := by
  intro hx
  have hm := curveConstantAutomorphism_mem_markedRing n (fieldInvolution n) hx
    (uniformizer n) (uniformizer_value_lt_one n).le
  have hi : fieldInvolution n (uniformizer n) = (coordinates n).R := by
    rw [← fieldInvolution_R]
    exact fieldInvolution_involutive n (coordinates n).R
  rw [hi] at hm
  change valuation n (coordinates n).R ≤ 1 at hm
  exact (not_le_of_gt (LaurentTower.R_value n).1) hm

theorem curveInvolution_moves_markedGeometricPoint (n : ℕ) :
    markedGeometricPoint n ≫ (curveInvolution n).hom ≠ markedGeometricPoint n := by
  intro he
  let x : constantsScheme n := IsLocalRing.closedPoint (LaurentTower.Constants n)
  have hx := congrArg (fun f : constantsScheme n ⟶ gluedScheme n => f x) he
  change (curveInvolution n).hom (markedGeometricPoint n x) = markedGeometricPoint n x at hx
  apply curveInvolution_moves_markedPoint n
  simpa only [markedGeometricPoint_value] using hx

theorem matrixCurveAction_weyl_moves_markedPoint (n : ℕ) :
    (matrixCurveAction n ⟨reeWeylGL n, reeWeyl_mem n⟩).hom (markedPoint n) ≠ markedPoint n := by
  rw [matrixCurveAction_weyl]
  exact curveInvolution_moves_markedPoint n

end Ree.RationalEquationField
