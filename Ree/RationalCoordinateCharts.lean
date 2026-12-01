/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalBaseGenericPoint
public import Ladic.RationalInversionCharts

/-! The two polynomial coordinate charts of the glued rational base and their
generic maps. They cover the whole scheme, including infinity. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

set_option backward.isDefEq.respectTransparency false in
theorem baseGenericPoint_infinity_chart (n : ℕ) :
    baseGenericPoint n =
      Spec.map (CommRingCat.ofHom (algebraMap (infinityBase n) (Base n))) ≫
        infinityBaseToGlued n := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap (overlapBase n) (Base n)))
  have ha : φ ≫ overlapBaseToAffine n =
      Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))) := by
    dsimp only [φ]
    rw [overlapBaseToAffine, ← Spec.map_comp]
    rfl
  have hi : φ ≫ overlapBaseToInfinity n =
      Spec.map (CommRingCat.ofHom (algebraMap (infinityBase n) (Base n))) := by
    dsimp only [φ]
    rw [overlapBaseToInfinity, ← Spec.map_comp]
    rfl
  rw [baseGenericPoint_chart, ← ha, Category.assoc]
  change φ ≫ (overlapBaseToAffine n ≫ pushout.inl _ _) = _
  rw [pushout.condition, ← Category.assoc, hi]
  rfl

def baseInversePolynomialIso (n : ℕ) :
    Spec (.of (PolynomialBase n)) ≅ infinityBaseScheme n :=
  Scheme.Spec.mapIso
    (Ladic.RationalInversion.polynomialEquiv (LaurentTower.Constants n)).symm.toRingEquiv.toCommRingCatIso.op

def baseInversePolynomialChart (n : ℕ) :
    Spec (.of (PolynomialBase n)) ⟶ gluedBaseScheme n :=
  (baseInversePolynomialIso n).hom ≫ infinityBaseToGlued n

instance baseInversePolynomialChart_open (n : ℕ) :
    IsOpenImmersion (baseInversePolynomialChart n) :=
  inferInstanceAs (IsOpenImmersion ((baseInversePolynomialIso n).hom ≫ infinityBaseToGlued n))

theorem baseInversePolynomialChart_generic (n : ℕ) :
    Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))) ≫
      baseInversePolynomialChart n =
    Spec.map (CommRingCat.ofHom
      (Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).symm.toRingHom) ≫
        baseGenericPoint n := by
  let e := Ladic.RationalInversion.polynomialEquiv (LaurentTower.Constants n)
  let σ := Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)
  have he : CommRingCat.ofHom e.symm.toRingHom ≫
      CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n)) =
      CommRingCat.ofHom (algebraMap (infinityBase n) (Base n)) ≫
        CommRingCat.ofHom σ.symm.toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    exact (Ladic.RationalInversion.coordinateInversion_symm_infinity
      (LaurentTower.Constants n) p).symm
  change Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))) ≫
    (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ infinityBaseToGlued n) = _
  rw [← Category.assoc, ← Spec.map_comp, he, Spec.map_comp, Category.assoc,
    ← baseGenericPoint_infinity_chart]

def baseCoordinateChart (n : ℕ) (b : Bool) :
    Spec (.of (PolynomialBase n)) ⟶ gluedBaseScheme n :=
  if b then baseInversePolynomialChart n else affineBaseToGlued n

def baseCoordinateFieldEquiv (n : ℕ) (b : Bool) :
    Base n ≃ₐ[LaurentTower.Constants n] Base n :=
  if b then (Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).symm
  else AlgEquiv.refl

instance baseCoordinateChart_open (n : ℕ) (b : Bool) :
    IsOpenImmersion (baseCoordinateChart n b) := by
  cases b
  · exact affineBaseToGlued_open n
  · exact baseInversePolynomialChart_open n

theorem baseCoordinateChart_generic (n : ℕ) (b : Bool) :
    Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))) ≫
      baseCoordinateChart n b =
    Spec.map (CommRingCat.ofHom (baseCoordinateFieldEquiv n b).toRingHom) ≫
      baseGenericPoint n := by
  cases b
  · change Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))) ≫
      affineBaseToGlued n = Spec.map (𝟙 (CommRingCat.of (Base n))) ≫ baseGenericPoint n
    rw [Spec.map_id, Category.id_comp, baseGenericPoint_chart]
  · exact baseInversePolynomialChart_generic n

theorem baseCoordinateChart_covered (n : ℕ) (z : gluedBaseScheme n) :
    ∃ b : Bool, ∃ x, baseCoordinateChart n b x = z := by
  obtain (⟨x, hx⟩ | ⟨y, hy⟩) := gluedBaseScheme_covered n z
  · exact ⟨false, x, hx⟩
  · obtain ⟨x, hx⟩ := (baseInversePolynomialIso n).hom.surjective y
    refine ⟨true, x, ?_⟩
    change infinityBaseToGlued n ((baseInversePolynomialIso n).hom x) = z
    rw [hx, hy]

end Ree.RationalEquationField
