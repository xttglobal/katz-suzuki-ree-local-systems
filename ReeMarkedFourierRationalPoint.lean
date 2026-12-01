/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeMarkedFrobeniusCoordinates
import ReeMarkedWeilFiber

/-! The marked point on the Kummer parameter maps to the rational Fourier
parameter one over Fq, with geometric Frobenius acting by inverse q-power. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
private abbrev K (n : ℕ) := LaurentTower.Constants n
private abbrev k (n : ℕ) := ReeField n
private abbrev inc (n : ℕ) := algebraMap (k n) (K n)

def markedFourierProjection (n : ℕ) :
    actualGm n ⟶ Spec (.of (Polynomial (k n))) :=
  multiplicativeLineInclusion (K n) ≫ reeAffineFourierFrobenius n ≫
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (inc n)))

private def coordinate (n : ℕ) : Polynomial (k n) →+* LaurentPolynomial (K n) :=
  Polynomial.toLaurent.comp ((Polynomial.eval₂RingHom Polynomial.C (X^(q n))).comp
    (Polynomial.mapRingHom (inc n)))

private theorem projection_spec (n : ℕ) :
    markedFourierProjection n = Spec.map (CommRingCat.ofHom (coordinate n)) := by
  unfold markedFourierProjection multiplicativeLineInclusion reeAffineFourierFrobenius coordinate
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

private theorem coordinate_C (n : ℕ) (c : k n) :
    coordinate n (Polynomial.C c) = LaurentPolynomial.C (inc n c) := by
  simp [coordinate]
private theorem coordinate_X (n : ℕ) :
    coordinate n X = LaurentPolynomial.T (q n) := by
  simp [coordinate, Polynomial.toLaurent_X_pow]

theorem markedFourierProjection_frobenius (n : ℕ) :
    (markedGmFrobenius n).hom ≫ markedFourierProjection n = markedFourierProjection n := by
  rw [projection_spec]
  change Spec.map (CommRingCat.ofHom (laurentCoefficientMap (originalEquationQFrobeniusConstants n).toRingHom)) ≫ _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f => Spec.map (CommRingCat.ofHom f))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, coordinate_C, laurentCoefficientMap_C, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact congrArg LaurentPolynomial.C (originalEquationQFrobeniusConstants_finite n c)
  · simp [coordinate_X, laurentCoefficientMap_T]

def markedFourierDefiningPoint (n : ℕ) : Spec (.of (k n)) ⟶ Spec (.of (Polynomial (k n))) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 1))

theorem markedFourierPoint_rational (n : ℕ) :
    markedPointOne n ≫ markedFourierProjection n = reeDefiningPoint (markedFourierDefiningPoint n) := by
  rw [projection_spec]
  change Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id (K n)) 1)) ≫ _ =
    Spec.map (CommRingCat.ofHom (inc n)) ≫ Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 1))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f => Spec.map (CommRingCat.ofHom f))
  apply Polynomial.ringHom_ext
  · intro c
    simp [coordinate_C, LaurentPolynomial.eval₂_C]
  · simp [coordinate_X, LaurentPolynomial.eval₂_T]

def markedFourierGeometricFrobenius (n : ℕ) :=
  MarkedWeil.arithmeticElement (markedPointOne n) (markedGmFrobenius n) (markedConstantFrobenius n)
    (markedPointOne_frobenius n) (markedFourierProjection n) (markedFourierProjection_frobenius n)

theorem markedFourierGeometricFrobenius_action (n : ℕ)
    (Y : FiniteEtaleOver (Spec (.of (Polynomial (k n)))))
    (p : (finiteEtaleGeometricFiber (markedPointOne n ≫ markedFourierProjection n)).obj Y) :
    ((markedFourierGeometricFrobenius n).hom.app Y p).val =
      (krullFieldSpecIso (definingKrullFrobenius n)).inv ≫ p.val := rfl

end Ree.RationalEquationField
