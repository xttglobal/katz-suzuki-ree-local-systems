/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalOrbitNormalizedProperArithmetic
import ReeFourierGrossOriginalImage
import Ladic.LaurentCoefficientMapNaturality
import ReePrimeArithmeticPoint

/-! Coefficient Frobenius on the original branch-normalized multiplicative
line, its degree-e cover, and the Fourier line over the defining field. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
private abbrev K (n : ℕ) := LaurentTower.Constants n
private abbrev Q (n : ℕ) := originalEquationQFrobeniusConstants n

private theorem laurentHomExt {k R : Type} [CommRing k] [CommRing R]
    {f g : LaurentPolynomial k →+* R}
    (C : ∀ c, f (LaurentPolynomial.C c) = g (LaurentPolynomial.C c))
    (T : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
  apply Polynomial.ringHom_ext
  · simpa only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C] using C
  · simpa only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X] using T

private def laurentQ (n : ℕ) : LaurentPolynomial (K n) ≃+* LaurentPolynomial (K n) :=
  RingEquiv.ofRingHom (laurentCoefficientMap (Q n).toRingHom)
    (laurentCoefficientMap (Q n).symm.toRingHom)
    (laurentHomExt (by simp [laurentCoefficientMap_C]) (by simp [laurentCoefficientMap_T]))
    (laurentHomExt (by simp [laurentCoefficientMap_C]) (by simp [laurentCoefficientMap_T]))

def markedGmFrobenius (n : ℕ) : actualGm n ≅ actualGm n :=
  Scheme.Spec.mapIso (laurentQ n).toCommRingCatIso.op

def markedPointOne (n : ℕ) : Spec (.of (K n)) ⟶ actualGm n :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id (K n)) 1))

def markedConstantFrobenius (n : ℕ) : Spec (.of (K n)) ≅ Spec (.of (K n)) :=
  Scheme.Spec.mapIso (Q n).toCommRingCatIso.op

theorem markedPointOne_frobenius (n : ℕ) :
    markedPointOne n ≫ (markedGmFrobenius n).hom =
      (markedConstantFrobenius n).hom ≫ markedPointOne n := by
  change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom (laurentCoefficientMap (Q n).toRingHom)) =
    Spec.map (CommRingCat.ofHom (Q n).toRingHom) ≫ Spec.map (CommRingCat.ofHom _)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f => Spec.map (CommRingCat.ofHom f))
  apply laurentHomExt <;> simp [laurentCoefficientMap_C, laurentCoefficientMap_T,
    LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]

theorem markedGmFrobenius_power (n m : ℕ) :
    (markedGmFrobenius n).hom ≫ laurentPowerSchemeMap (K n) m =
      laurentPowerSchemeMap (K n) m ≫ (markedGmFrobenius n).hom := by
  change Spec.map (CommRingCat.ofHom (laurentCoefficientMap (Q n).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (laurentPowerRingHom _ _)) =
    Spec.map (CommRingCat.ofHom (laurentPowerRingHom _ _)) ≫
      Spec.map (CommRingCat.ofHom (laurentCoefficientMap (Q n).toRingHom))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f => Spec.map (CommRingCat.ofHom f))
  apply laurentHomExt
  · intro c
    simp [laurentPowerRingHom, laurentCoefficientMap_C, LaurentPolynomial.eval₂_C]
  · simp [laurentPowerRingHom_variable, laurentCoefficientMap_T]

theorem markedPointOne_power (n m : ℕ) :
    markedPointOne n ≫ laurentPowerSchemeMap (K n) m = markedPointOne n := by
  change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom (laurentPowerRingHom _ _)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f => Spec.map (CommRingCat.ofHom f))
  apply laurentHomExt
  · intro c
    simp [laurentPowerRingHom, LaurentPolynomial.eval₂_C]
  · simp [laurentPowerRingHom_variable, LaurentPolynomial.eval₂_T]

theorem markedGmImmersion_chart (n : ℕ) : baseStandardGmImmersion n =
    multiplicativeLineInclusion (K n) ≫ affineBaseToGlued n := by
  change Spec.map (CommRingCat.ofHom (baseOverlapLaurentEquiv n).toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (overlapBase n))) ≫ _) = _
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply congrArg (fun f => Spec.map (CommRingCat.ofHom f))
  exact RingHom.ext (fun p => (baseOverlapLaurentEquiv n).commutes p)

private theorem markedAffineFrobenius (n : ℕ) :
    affineBaseToGlued n ≫ (originalOrbitCoefficientQFrobeniusCurve n).hom =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (Q n).toRingHom)) ≫ affineBaseToGlued n := by
  apply affineFractionGenericHom_ext (K := Base n)
  change Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))) ≫
    (affineBaseToGlued n ≫ _) = Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))) ≫ _
  rw [← Category.assoc, ← baseGenericPoint_chart, originalOrbitCoefficientQFrobeniusCurve_generic,
    baseGenericPoint_chart, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := Base n) (L := Base n)
    (Polynomial.mapEquiv (Q n)))

theorem markedGmImmersion_frobenius (n : ℕ) :
    (markedGmFrobenius n).hom ≫ baseStandardGmImmersion n =
      baseStandardGmImmersion n ≫ (originalOrbitCoefficientQFrobeniusCurve n).hom := by
  rw [markedGmImmersion_chart, Category.assoc, markedAffineFrobenius, ← Category.assoc, ← Category.assoc]
  congr 1
  change Spec.map (CommRingCat.ofHom (laurentCoefficientMap (Q n).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom Polynomial.toLaurent) =
    Spec.map (CommRingCat.ofHom Polynomial.toLaurent) ≫ Spec.map (CommRingCat.ofHom _)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext (laurentCoefficientMap_toLaurent _))

end Ree.RationalEquationField
