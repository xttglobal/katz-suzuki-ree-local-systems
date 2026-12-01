/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateNormalizationChart
public import Ree.QuotientNormalizationTower

/-! The finite integral-closure tower is the Borel quotient cover on the
normalization charts. The comparison is an equality of scheme morphisms,
proved by agreement on the common function field. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.defeqAttrib.useBackward true

def reeNormalizationTowerMap (n : ℕ) :
    Spec (.of (reeQuotientNormalization n)) ⟶ Spec (.of (reeIntermediateNormalization n)) :=
  Spec.map (CommRingCat.ofHom (reeIntermediateNormalizationToFull n).toRingHom)

theorem reeNormalizationTowerMap_ring_square (n : ℕ) :
    (algebraMap (reeQuotientNormalization n) (embeddedField n)).comp
      (reeIntermediateNormalizationToFull n).toRingHom =
    (algebraMap (Base n) (embeddedField n)).comp
      (algebraMap (reeIntermediateNormalization n) (Base n)) := rfl

theorem reeNormalizationTowerMap_generic (n : ℕ) :
    Spec.map (CommRingCat.ofHom (R := reeQuotientNormalization n) (S := embeddedField n) (algebraMap (reeQuotientNormalization n) (embeddedField n))) ≫
      reeNormalizationTowerMap n =
    Spec.map (CommRingCat.ofHom (R := Base n) (S := embeddedField n) (algebraMap (Base n) (embeddedField n))) ≫
      Spec.map (CommRingCat.ofHom (R := reeIntermediateNormalization n) (S := Base n) (algebraMap (reeIntermediateNormalization n) (Base n))) := by
  have h := congrArg (fun a => Spec.map (CommRingCat.ofHom a))
    (reeNormalizationTowerMap_ring_square n)
  exact (Spec.map_comp
    (CommRingCat.ofHom (reeIntermediateNormalizationToFull n).toRingHom)
    (CommRingCat.ofHom (R := reeQuotientNormalization n) (S := embeddedField n) (algebraMap (reeQuotientNormalization n) (embeddedField n)))).symm.trans
      (h.trans (Spec.map_comp
        (CommRingCat.ofHom (R := reeIntermediateNormalization n) (S := Base n) (algebraMap (reeIntermediateNormalization n) (Base n)))
        (CommRingCat.ofHom (R := Base n) (S := embeddedField n) (algebraMap (Base n) (embeddedField n)))))

theorem reeNormalizationTowerChart_factor (n : ℕ) :
    reeNormalizationTowerMap n ≫ reeIntermediateNormalizationChart n =
      reeQuotientNormalizationChart n ≫ gluedCoverMap n := by
  have h :
      Spec.map (CommRingCat.ofHom (R := reeQuotientNormalization n) (S := embeddedField n) (algebraMap (reeQuotientNormalization n) (embeddedField n))) ≫
        (reeNormalizationTowerMap n ≫ reeIntermediateNormalizationChart n) =
      Spec.map (CommRingCat.ofHom (R := reeQuotientNormalization n) (S := embeddedField n) (algebraMap (reeQuotientNormalization n) (embeddedField n))) ≫
        (reeQuotientNormalizationChart n ≫ gluedCoverMap n) := by
    let η := Spec.map (CommRingCat.ofHom
      (algebraMap (reeQuotientNormalization n) (embeddedField n)))
    let ψ := Spec.map (CommRingCat.ofHom (R := Base n) (S := embeddedField n) (algebraMap (Base n) (embeddedField n)))
    let θ := Spec.map (CommRingCat.ofHom (R := reeIntermediateNormalization n) (S := Base n) (algebraMap (reeIntermediateNormalization n) (Base n)))
    calc
      η ≫ (reeNormalizationTowerMap n ≫ reeIntermediateNormalizationChart n) =
          (η ≫ reeNormalizationTowerMap n) ≫ reeIntermediateNormalizationChart n :=
        (Category.assoc _ _ _).symm
      _ = (ψ ≫ θ) ≫ reeIntermediateNormalizationChart n :=
        congrArg (fun f => f ≫ reeIntermediateNormalizationChart n) (reeNormalizationTowerMap_generic n)
      _ = ψ ≫ (θ ≫ reeIntermediateNormalizationChart n) := Category.assoc _ _ _
      _ = ψ ≫ baseGenericPoint n :=
        congrArg (fun f => ψ ≫ f) (reeIntermediateNormalizationChart_generic n)
      _ = equationGenericPoint n ≫ gluedCoverMap n := (gluedCover_generic_factor n).symm
      _ = (η ≫ reeQuotientNormalizationChart n) ≫ gluedCoverMap n :=
        congrArg (fun f => f ≫ gluedCoverMap n) (reeQuotientNormalizationChart_generic n).symm
      _ = η ≫ (reeQuotientNormalizationChart n ≫ gluedCoverMap n) := Category.assoc _ _ _
  apply Ladic.hom_eq_of_generic_eq
  let e := Ladic.fractionGenericIso (.of (reeQuotientNormalization n)) (embeddedField n)
  apply (cancel_epi e.hom).mp
  simpa only [e, ← Category.assoc, Ladic.fractionGenericIso_chart] using h

end Ree.RationalEquationField
