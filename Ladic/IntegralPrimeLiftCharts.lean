/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IntegralPrimeResiduePoint

/-! Residue-point transport through a commuting integral tower chart. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [Algebra.IsIntegral A B] [FaithfulSMul A B] (P : Ideal A) [P.IsPrime]

theorem integralPrimeLiftResidueMap_liesOver :
    (RingHom.ker (integralPrimeLiftResidueMap A B P)).LiesOver P :=
  Eq.mp (congrArg (fun I : Ideal B => I.LiesOver P)
    (integralPrimeLiftResidueMap_kernel A B P).symm) (integralPrimeLift_liesOver A B P)

theorem integralPrimeLift_chart_point {X Y : Scheme.{u}}
    (i : Spec (.of B) ⟶ X) (j : Spec (.of A) ⟶ Y) (f : X ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j = i ≫ f) :
    f ((Spec.map (CommRingCat.ofHom (integralPrimeLiftResidueMap A B P)) ≫ i)
      (IsLocalRing.closedPoint (integralPrimeLiftSpectrum A B P).asIdeal.ResidueField)) =
        j (⟨P, inferInstance⟩ : PrimeSpectrum A) := by
  have ht := congrArg (fun g => g (integralPrimeLiftSpectrum A B P)) h
  have hc : Spec.map (CommRingCat.ofHom (algebraMap A B))
      (integralPrimeLiftSpectrum A B P) = (⟨P, inferInstance⟩ : PrimeSpectrum A) :=
    PrimeSpectrum.ext (integralPrimeLift_comap A B P)
  exact (congrArg (fun Q => f (i Q)) (integralPrimeLiftResidueMap_point A B P)).trans
    (ht.symm.trans (congrArg (fun Q => j Q) hc))

end Ladic
