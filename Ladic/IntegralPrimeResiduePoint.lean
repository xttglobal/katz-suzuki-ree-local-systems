/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NormalizationChartPointAction
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! A prime in an integral faithful extension, together with its
residue-field point. The original contracted prime is retained. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [Algebra.IsIntegral A B] [FaithfulSMul A B] (P : Ideal A) [P.IsPrime]

def integralPrimeLift : P.primesOver B := Classical.choice inferInstance

def integralPrimeLiftSpectrum : PrimeSpectrum B :=
  ⟨(integralPrimeLift A B P).1, (integralPrimeLift A B P).property.1⟩

instance integralPrimeLift_liesOver : (integralPrimeLiftSpectrum A B P).asIdeal.LiesOver P :=
  (integralPrimeLift A B P).property.2

theorem integralPrimeLift_comap :
    (integralPrimeLiftSpectrum A B P).asIdeal.comap (algebraMap A B) = P :=
  (Ideal.liesOver_iff _ _).mp (integralPrimeLift_liesOver A B P) |>.symm

def integralPrimeLiftResidueMap :
    B →+* (integralPrimeLiftSpectrum A B P).asIdeal.ResidueField :=
  algebraMap B (integralPrimeLiftSpectrum A B P).asIdeal.ResidueField

theorem integralPrimeLiftResidueMap_kernel :
    RingHom.ker (integralPrimeLiftResidueMap A B P) = (integralPrimeLiftSpectrum A B P).asIdeal :=
  Ideal.ker_algebraMap_residueField _

theorem integralPrimeLiftResidueMap_point :
    Spec.map (CommRingCat.ofHom (integralPrimeLiftResidueMap A B P))
      (IsLocalRing.closedPoint (integralPrimeLiftSpectrum A B P).asIdeal.ResidueField) =
        integralPrimeLiftSpectrum A B P := by
  rw [spec_fieldPoint_eq_ker]
  apply PrimeSpectrum.ext
  exact integralPrimeLiftResidueMap_kernel A B P

end Ladic
