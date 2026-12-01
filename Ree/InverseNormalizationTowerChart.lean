/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateInverseNormalizationChart
public import Ree.QuotientInverseNormalizationTower

/-! Inverse-target normalization specialization.
 The finite integral-closure tower is the Borel quotient cover
on the normalization charts. The comparison is an equality of scheme
morphisms, proved by agreement on the common function field. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.defeqAttrib.useBackward true

def reeInverseNormalizationTowerMap (n : ℕ) :
    Spec (.of (reeQuotientInverseNormalization n)) ⟶ Spec (.of (reeIntermediateInverseNormalization n)) :=
  Spec.map (CommRingCat.ofHom (reeIntermediateInverseNormalizationToFull n).toRingHom)

theorem reeInverseNormalizationTowerMap_ring_square (n : ℕ) :
    (algebraMap (reeQuotientInverseNormalization n) (embeddedField n)).comp
      (reeIntermediateInverseNormalizationToFull n).toRingHom =
    (algebraMap (Base n) (embeddedField n)).comp
      (algebraMap (reeIntermediateInverseNormalization n) (Base n)) := rfl

theorem reeInverseNormalizationTowerMap_generic (n : ℕ) :
    Spec.map (CommRingCat.ofHom (R := reeQuotientInverseNormalization n) (S := embeddedField n) (algebraMap (reeQuotientInverseNormalization n) (embeddedField n))) ≫
      reeInverseNormalizationTowerMap n =
    Spec.map (CommRingCat.ofHom (R := Base n) (S := embeddedField n) (algebraMap (Base n) (embeddedField n))) ≫
      Spec.map (CommRingCat.ofHom (R := reeIntermediateInverseNormalization n) (S := Base n) (algebraMap (reeIntermediateInverseNormalization n) (Base n))) := by
  have h := congrArg (fun a => Spec.map (CommRingCat.ofHom a))
    (reeInverseNormalizationTowerMap_ring_square n)
  exact (Spec.map_comp
    (CommRingCat.ofHom (reeIntermediateInverseNormalizationToFull n).toRingHom)
    (CommRingCat.ofHom (R := reeQuotientInverseNormalization n) (S := embeddedField n) (algebraMap (reeQuotientInverseNormalization n) (embeddedField n)))).symm.trans
      (h.trans (Spec.map_comp
        (CommRingCat.ofHom (R := reeIntermediateInverseNormalization n) (S := Base n) (algebraMap (reeIntermediateInverseNormalization n) (Base n)))
        (CommRingCat.ofHom (R := Base n) (S := embeddedField n) (algebraMap (Base n) (embeddedField n)))))

theorem reeInverseNormalizationTowerChart_factor (n : ℕ) :
    reeInverseNormalizationTowerMap n ≫ reeIntermediateInverseNormalizationChart n =
      reeQuotientInverseNormalizationChart n ≫ gluedCoverMap n := by
  have h :
      Spec.map (CommRingCat.ofHom (R := reeQuotientInverseNormalization n) (S := embeddedField n) (algebraMap (reeQuotientInverseNormalization n) (embeddedField n))) ≫
        (reeInverseNormalizationTowerMap n ≫ reeIntermediateInverseNormalizationChart n) =
      Spec.map (CommRingCat.ofHom (R := reeQuotientInverseNormalization n) (S := embeddedField n) (algebraMap (reeQuotientInverseNormalization n) (embeddedField n))) ≫
        (reeQuotientInverseNormalizationChart n ≫ gluedCoverMap n) := by
    let η := Spec.map (CommRingCat.ofHom
      (algebraMap (reeQuotientInverseNormalization n) (embeddedField n)))
    let ψ := Spec.map (CommRingCat.ofHom (R := Base n) (S := embeddedField n) (algebraMap (Base n) (embeddedField n)))
    let θ := Spec.map (CommRingCat.ofHom (R := reeIntermediateInverseNormalization n) (S := Base n) (algebraMap (reeIntermediateInverseNormalization n) (Base n)))
    calc
      η ≫ (reeInverseNormalizationTowerMap n ≫ reeIntermediateInverseNormalizationChart n) =
          (η ≫ reeInverseNormalizationTowerMap n) ≫ reeIntermediateInverseNormalizationChart n :=
        (Category.assoc _ _ _).symm
      _ = (ψ ≫ θ) ≫ reeIntermediateInverseNormalizationChart n :=
        congrArg (fun f => f ≫ reeIntermediateInverseNormalizationChart n) (reeInverseNormalizationTowerMap_generic n)
      _ = ψ ≫ (θ ≫ reeIntermediateInverseNormalizationChart n) := Category.assoc _ _ _
      _ = ψ ≫ baseGenericPoint n :=
        congrArg (fun f => ψ ≫ f) (reeIntermediateInverseNormalizationChart_generic n)
      _ = equationGenericPoint n ≫ gluedCoverMap n := (gluedCover_generic_factor n).symm
      _ = (η ≫ reeQuotientInverseNormalizationChart n) ≫ gluedCoverMap n :=
        congrArg (fun f => f ≫ gluedCoverMap n) (reeQuotientInverseNormalizationChart_generic n).symm
      _ = η ≫ (reeQuotientInverseNormalizationChart n ≫ gluedCoverMap n) := Category.assoc _ _ _
  apply Ladic.hom_eq_of_generic_eq
  let e := Ladic.fractionGenericIso (.of (reeQuotientInverseNormalization n)) (embeddedField n)
  apply (cancel_epi e.hom).mp
  simpa only [e, ← Category.assoc, Ladic.fractionGenericIso_chart] using h

end Ree.RationalEquationField
