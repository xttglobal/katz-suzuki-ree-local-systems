/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualRationalBaseTranslationCharts

/-! Coordinate inversion on the original rational quotient base exchanges
its zero and infinity points. This uses the proper-model extension and the
inverse polynomial chart, rather than an abstract P1 action. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem rationalCoordinateInversion_symm (n : ℕ) :
    (Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).symm =
      Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n) := by
  let σ := Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)
  have h : σ.symm.toAlgHom.comp
      (IsScalarTower.toAlgHom (LaurentTower.Constants n) (PolynomialBase n) (Base n)) =
      σ.toAlgHom.comp
        (IsScalarTower.toAlgHom (LaurentTower.Constants n) (PolynomialBase n) (Base n)) := by
    apply Polynomial.algHom_ext
    exact (Ladic.RationalInversion.coordinateInversion_symm_X (LaurentTower.Constants n)).trans
      (Ladic.RationalInversion.coordinateInversion_X (LaurentTower.Constants n)).symm
  have hh : σ.symm.toRingHom = σ.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := PolynomialBase n)
    intro p
    exact AlgHom.congr_fun h p
  exact AlgEquiv.ext (fun x => RingHom.congr_fun hh x)

def baseInversionAutomorphism (n : ℕ) : gluedBaseScheme n ≅ gluedBaseScheme n :=
  baseRationalAutomorphism n
    (Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).symm

theorem baseInversionAutomorphism_affine (n : ℕ) :
    affineBaseToGlued n ≫ (baseInversionAutomorphism n).hom =
      baseInversePolynomialChart n := by
  apply affineFractionGenericHom_ext (K := Base n)
  rw [← Category.assoc, ← baseGenericPoint_chart]
  change baseGenericPoint n ≫ (baseRationalAutomorphism n
    (Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).symm).hom = _
  rw [baseRationalAutomorphism_generic]
  exact (baseInversePolynomialChart_generic n).symm

theorem baseInversionAutomorphism_square (n : ℕ) :
    (baseInversionAutomorphism n).hom ≫ (baseInversionAutomorphism n).hom =
      𝟙 (gluedBaseScheme n) := by
  let σ := (Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).symm
  let s := Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op
  have hs : s.hom = s.inv := by
    change Spec.map (CommRingCat.ofHom
      (Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).symm.toRingHom) =
      Spec.map (CommRingCat.ofHom
        (Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).toRingHom)
    exact congrArg (fun τ : Base n ≃ₐ[LaurentTower.Constants n] Base n =>
      Spec.map (CommRingCat.ofHom τ.toRingHom)) (rationalCoordinateInversion_symm n)
  have hss : s.hom ≫ s.hom = 𝟙 _ :=
    (congrArg (fun f => s.hom ≫ f) hs).trans s.hom_inv_id
  apply Ladic.hom_eq_of_generic_eq
  apply (cancel_epi (baseGenericIso n).hom).mp
  change baseGenericPoint n ≫
      ((baseRationalAutomorphism n σ).hom ≫ (baseRationalAutomorphism n σ).hom) =
    baseGenericPoint n ≫ 𝟙 _
  rw [← Category.assoc, baseRationalAutomorphism_generic, Category.assoc,
    baseRationalAutomorphism_generic, ← Category.assoc]
  change (s.hom ≫ s.hom) ≫ baseGenericPoint n = baseGenericPoint n ≫ 𝟙 _
  rw [hss, Category.id_comp, Category.comp_id]

theorem baseInversionAutomorphism_zero (n : ℕ) :
    (baseInversionAutomorphism n).hom (baseFinitePoint n 0) = baseInfinityPoint n :=
  congrArg (fun f : affineBase n ⟶ gluedBaseScheme n =>
    f ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩)
      (baseInversionAutomorphism_affine n)

theorem baseInversionAutomorphism_infinity (n : ℕ) :
    (baseInversionAutomorphism n).hom (baseInfinityPoint n) = baseFinitePoint n 0 := by
  have h := congrArg (fun f : gluedBaseScheme n ⟶ gluedBaseScheme n =>
    f (baseFinitePoint n 0)) (baseInversionAutomorphism_square n)
  change (baseInversionAutomorphism n).hom
    ((baseInversionAutomorphism n).hom (baseFinitePoint n 0)) = baseFinitePoint n 0 at h
  rw [baseInversionAutomorphism_zero] at h
  exact h

end Ree.RationalEquationField
