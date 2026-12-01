/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateQuotientCurve
public import Ree.GrossQuotientFlat

/-! Finiteness and flatness of the intermediate rational cover. Fibers
are images of the already proved finite full-quotient fibers; flatness
follows from injective maps of valuation-ring stalks. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem reeIntermediateCurve_fiber_image (n : ℕ) (y : gluedBaseScheme n) :
    reeIntermediateCurve n ⁻¹' {y} =
      gluedCoverMap n '' (reeQuotientCurve n ⁻¹' {y}) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := (gluedCoverMap_surjective n).surj z
    refine ⟨x, ?_, rfl⟩
    exact (congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f x)
      (reeIntermediateCurve_factor n)).symm.trans hz
  · rintro ⟨x, hx, rfl⟩
    exact (congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f x)
      (reeIntermediateCurve_factor n)).trans hx

theorem reeIntermediateCurve_finite_fiber (n : ℕ) (y : gluedBaseScheme n) :
    (reeIntermediateCurve n ⁻¹' {y}).Finite := by
  rw [reeIntermediateCurve_fiber_image]
  exact (reeQuotientCurve_finite_fiber n y).image (gluedCoverMap n)

instance reeIntermediateCurve_locallyQuasiFinite (n : ℕ) :
    LocallyQuasiFinite (reeIntermediateCurve n) :=
  LocallyQuasiFinite.of_finite_preimage_singleton (reeIntermediateCurve n)
    (reeIntermediateCurve_finite_fiber n)

instance reeIntermediateCurve_finite (n : ℕ) : IsFinite (reeIntermediateCurve n) :=
  IsFinite.of_isProper_of_locallyQuasiFinite (reeIntermediateCurve n)

theorem reeIntermediateCurve_genericPoint (n : ℕ) :
    reeIntermediateCurve n (genericPoint (gluedBaseScheme n)) =
      genericPoint (gluedBaseScheme n) :=
  Ladic.genericPoint_eq_of_surjective (reeIntermediateCurve n) (reeIntermediateCurve n).surjective

def reeIntermediateFunctionFieldMap (n : ℕ) :
    (gluedBaseScheme n).functionField →+* (gluedBaseScheme n).functionField :=
  Ladic.functionFieldMap (reeIntermediateCurve n) (reeIntermediateCurve_genericPoint n)

theorem reeIntermediateCurve_stalkMap_injective (n : ℕ) (x : gluedBaseScheme n) :
    Function.Injective ((reeIntermediateCurve n).stalkMap x).hom := by
  let f := reeIntermediateCurve n
  have hsq := Ladic.functionFieldMap_stalk f (reeIntermediateCurve_genericPoint n) x
  intro a b hab
  apply IsFractionRing.injective ((gluedBaseScheme n).presheaf.stalk (f x))
    (gluedBaseScheme n).functionField
  apply (reeIntermediateFunctionFieldMap n).injective
  exact (RingHom.congr_fun hsq a).trans
    ((congrArg (algebraMap _ (gluedBaseScheme n).functionField) hab).trans
      (RingHom.congr_fun hsq b).symm)

instance reeIntermediateCurve_flat (n : ℕ) : Flat (reeIntermediateCurve n) := by
  apply Flat.of_stalkMap
  intro x
  let R := (gluedBaseScheme n).presheaf.stalk (reeIntermediateCurve n x)
  let S := (gluedBaseScheme n).presheaf.stalk x
  let f : R →+* S := ((reeIntermediateCurve n).stalkMap x).hom
  letI : Algebra R S := f.toAlgebra
  change Module.Flat R S
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r s hrs
  change f r * s = 0 at hrs
  rcases mul_eq_zero.mp hrs with hr | hs
  · exact Or.inl (reeIntermediateCurve_stalkMap_injective n x (hr.trans (map_zero f).symm))
  · exact Or.inr hs

end Ree.RationalEquationField
