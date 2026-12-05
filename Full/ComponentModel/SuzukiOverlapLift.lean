/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ASModel

/-! # Ring maps out of the affine and overlap charts of the AS model

Local copies (prefix `sz`) of the affine/overlap lift factory of
`Full/ComponentModel/ReeChartAlgebra.lean`, which cannot be imported next to
`ASClosedFibreRings.lean` (both declare `asInfinityOverlap_root`). -/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic
open scoped TensorProduct LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem szAdjoinRoot_ringHom_ext {R S : Type*} [CommRing R] [CommRing S] {f : R[X]}
    {g₁ g₂ : AdjoinRoot f →+* S}
    (hb : g₁.comp (AdjoinRoot.of f) = g₂.comp (AdjoinRoot.of f))
    (hr : g₁ (AdjoinRoot.root f) = g₂ (AdjoinRoot.root f)) : g₁ = g₂ := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    exact RingHom.congr_fun hb a
  · exact hr

variable {O : Type} [CommRing O] [Nontrivial O] {p : ℕ} [Fact p.Prime] {m : ℕ} {F : O[X]}
variable {R : Type} [CommRing R] (ι : O →+* R)

/-! ## The three lifts -/

/-- `Z ↦ Z`, `W ↦ W`. -/
def szAffineLift (Z W : R) (h : W ^ p - W = F.eval₂ ι Z) : asAffineRing O p F →+* R :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom ι Z) W (by
    rw [primeASPolynomial_eval₂, coe_eval₂RingHom, h, sub_self])

theorem szAffineLift_generator (Z W : R) (h : W ^ p - W = F.eval₂ ι Z) :
    szAffineLift ι Z W h (primeASGenerator p F) = W :=
  AdjoinRoot.lift_root _

theorem szAffineLift_base (Z W : R) (h : W ^ p - W = F.eval₂ ι Z) :
    (szAffineLift ι Z W h).comp (algebraMap O[X] (asAffineRing O p F)) =
      Polynomial.eval₂RingHom ι Z := by
  apply RingHom.ext
  intro q
  rw [RingHom.comp_apply, szAffineLift, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

/-- `O[T,T⁻¹] → R`, `T ↦ τ`. -/
def szLaurentEval (τ : Rˣ) : O[T;T⁻¹] →+* R := LaurentPolynomial.eval₂ ι τ

theorem szLaurentEval_opposite (τ : Rˣ) :
    (szLaurentEval ι τ).comp (asOpposite O) = Polynomial.eval₂RingHom ι ((τ⁻¹ : Rˣ) : R) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [szLaurentEval, asOpposite, LaurentPolynomial.eval₂_C]
  · simp only [szLaurentEval, asOpposite, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
    rw [LaurentPolynomial.eval₂_T]
    simp

theorem szLaurentEval_laurent (τ : Rˣ) :
    (szLaurentEval ι τ).comp (asLaurent O) = Polynomial.eval₂RingHom ι (τ : R) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [szLaurentEval, asLaurent, LaurentPolynomial.eval₂_C]
  · simp only [szLaurentEval, asLaurent, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
    rw [LaurentPolynomial.eval₂_T]
    simp

/-- `T ↦ τ`, `W ↦ W`, given `W^p − W = F(τ⁻¹)`. -/
def szOverlapLift (τ : Rˣ) (W : R) (h : W ^ p - W = F.eval₂ ι ((τ⁻¹ : Rˣ) : R)) :
    asOverlapRing O p F →+* R :=
  AdjoinRoot.lift (szLaurentEval ι τ) W (by
    rw [primeASPolynomial_eval₂, ← RingHom.comp_apply, szLaurentEval_opposite, coe_eval₂RingHom,
      h, sub_self])

theorem szOverlapLift_generator (τ : Rˣ) (W : R) (h : W ^ p - W = F.eval₂ ι ((τ⁻¹ : Rˣ) : R)) :
    szOverlapLift ι τ W h (primeASGenerator p (asOpposite O F)) = W :=
  AdjoinRoot.lift_root _

theorem szOverlapLift_base (τ : Rˣ) (W : R) (h : W ^ p - W = F.eval₂ ι ((τ⁻¹ : Rˣ) : R)) :
    (szOverlapLift ι τ W h).comp (algebraMap O[T;T⁻¹] (asOverlapRing O p F)) =
      szLaurentEval ι τ := by
  apply RingHom.ext
  intro q
  rw [RingHom.comp_apply, szOverlapLift, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

/-! ## The overlap maps on generators -/

theorem szAffineOverlap_generator :
    asAffineOverlap (O := O) (p := p) (F := F) (primeASGenerator p F) =
      primeASGenerator p (asOpposite O F) := by
  letI := (asOpposite O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  exact primeASTensorForward_generator p (B := O[T;T⁻¹]) F

/-! ## Compatibility of the lifts -/

theorem szOverlapLift_affine (τ : Rˣ) (W : R) (h : W ^ p - W = F.eval₂ ι ((τ⁻¹ : Rˣ) : R)) :
    (szOverlapLift ι τ W h).comp (asAffineOverlap (O := O) (p := p) (F := F)) =
      szAffineLift ι ((τ⁻¹ : Rˣ) : R) W h := by
  apply szAdjoinRoot_ringHom_ext
  · change (szOverlapLift ι τ W h).comp ((asAffineOverlap (O := O) (p := p) (F := F)).comp
        (algebraMap O[X] (asAffineRing O p F))) =
      (szAffineLift ι ((τ⁻¹ : Rˣ) : R) W h).comp (algebraMap O[X] (asAffineRing O p F))
    rw [asAffineOverlap_base, szAffineLift_base, ← RingHom.comp_assoc, szOverlapLift_base,
      szLaurentEval_opposite]
  · change szOverlapLift ι τ W h (asAffineOverlap (primeASGenerator p F)) =
      szAffineLift ι ((τ⁻¹ : Rˣ) : R) W h (primeASGenerator p F)
    rw [szAffineOverlap_generator, szOverlapLift_generator, szAffineLift_generator]


end Katz.ComponentModel

#print axioms Katz.ComponentModel.szOverlapLift_affine
