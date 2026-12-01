/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientInverseNormalizationChart
public import Ree.QuotientInverseNormalizationAction

/-! Inverse-target normalization specialization.
 The normalization chart intertwines the matrix action on
the equation curve with the inherited action on its integral closure.
The inverse in the ring action accounts for the contravariance of Spec. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace

private theorem hom_eq_of_fraction_generic (R : CommRingCat) (K : Type)
    [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {Y : Scheme} [Y.IsSeparated] (f g : Spec R ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ g) : f = g := by
  apply Ladic.hom_eq_of_generic_eq
  apply (cancel_epi (Ladic.fractionGenericIso R K).hom).mp
  simpa only [← Category.assoc, Ladic.fractionGenericIso_chart] using h

def reeQuotientInverseNormalizationActionMap (n : ℕ) (g : ReeMatrixGroup n) :
    Spec (.of (reeQuotientInverseNormalization n)) ⟶ Spec (.of (reeQuotientInverseNormalization n)) :=
  Spec.map (CommRingCat.ofHom
    (MulSemiringAction.toRingHom (ReeMatrixGroup n) (reeQuotientInverseNormalization n) g⁻¹))

theorem reeQuotientInverseNormalization_action_ring_square (n : ℕ) (g : ReeMatrixGroup n) :
    (algebraMap (reeQuotientInverseNormalization n) (embeddedField n)).comp
      (MulSemiringAction.toRingHom (ReeMatrixGroup n) (reeQuotientInverseNormalization n) g⁻¹) =
    (matrixFieldAction n g)⁻¹.toRingEquiv.toRingHom.comp
      (algebraMap (reeQuotientInverseNormalization n) (embeddedField n)) := by
  apply RingHom.ext
  intro x
  change matrixFieldAction n g⁻¹ (x : embeddedField n) =
    (matrixFieldAction n g)⁻¹ (x : embeddedField n)
  exact congrArg (fun a : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n =>
    a (x : embeddedField n)) (map_inv (matrixFieldAction n) g)

set_option backward.isDefEq.respectTransparency false in
theorem reeQuotientInverseNormalizationActionMap_generic (n : ℕ) (g : ReeMatrixGroup n) :
    Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInverseNormalization n) (embeddedField n))) ≫
      reeQuotientInverseNormalizationActionMap n g =
    Spec.map (CommRingCat.ofHom (matrixFieldAction n g)⁻¹.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInverseNormalization n) (embeddedField n))) := by
  have h := congrArg (fun a => Spec.map (CommRingCat.ofHom a))
    (reeQuotientInverseNormalization_action_ring_square n g)
  exact (Spec.map_comp
    (CommRingCat.ofHom (MulSemiringAction.toRingHom (ReeMatrixGroup n) (reeQuotientInverseNormalization n) g⁻¹))
    (CommRingCat.ofHom (algebraMap (reeQuotientInverseNormalization n) (embeddedField n)))).symm.trans
      (h.trans (Spec.map_comp
        (CommRingCat.ofHom (algebraMap (reeQuotientInverseNormalization n) (embeddedField n)))
        (CommRingCat.ofHom (matrixFieldAction n g)⁻¹.toRingEquiv.toRingHom)))

theorem reeQuotientInverseNormalizationChart_equivariant (n : ℕ) (g : ReeMatrixGroup n) :
    reeQuotientInverseNormalizationActionMap n g ≫ reeQuotientInverseNormalizationChart n =
      reeQuotientInverseNormalizationChart n ≫ (matrixCurveAction n g).hom := by
  apply hom_eq_of_fraction_generic (.of (reeQuotientInverseNormalization n)) (embeddedField n)
  let η := Spec.map (CommRingCat.ofHom
    (algebraMap (reeQuotientInverseNormalization n) (embeddedField n)))
  let σ := Spec.map (CommRingCat.ofHom (matrixFieldAction n g)⁻¹.toRingEquiv.toRingHom)
  calc
    η ≫ (reeQuotientInverseNormalizationActionMap n g ≫ reeQuotientInverseNormalizationChart n) =
        (η ≫ reeQuotientInverseNormalizationActionMap n g) ≫ reeQuotientInverseNormalizationChart n :=
      (Category.assoc _ _ _).symm
    _ = (σ ≫ η) ≫ reeQuotientInverseNormalizationChart n :=
      congrArg (fun a => a ≫ reeQuotientInverseNormalizationChart n)
        (reeQuotientInverseNormalizationActionMap_generic n g)
    _ = σ ≫ (η ≫ reeQuotientInverseNormalizationChart n) := Category.assoc _ _ _
    _ = σ ≫ equationGenericPoint n :=
      congrArg (fun a => σ ≫ a) (reeQuotientInverseNormalizationChart_generic n)
    _ = equationGenericPoint n ≫ (matrixCurveAction n g).hom := (matrixCurveAction_generic n g).symm
    _ = (η ≫ reeQuotientInverseNormalizationChart n) ≫ (matrixCurveAction n g).hom :=
      congrArg (fun a => a ≫ (matrixCurveAction n g).hom) (reeQuotientInverseNormalizationChart_generic n).symm
    _ = η ≫ (reeQuotientInverseNormalizationChart n ≫ (matrixCurveAction n g).hom) := Category.assoc _ _ _

end Ree.RationalEquationField
