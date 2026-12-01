/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientNormalizationChart

/-! The normalization chart intertwines the matrix action on the
equation curve with the inherited action on its integral closure. The
inverse in the ring action accounts for the contravariance of Spec. -/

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

def reeQuotientNormalizationActionMap (n : ℕ) (g : ReeMatrixGroup n) :
    Spec (.of (reeQuotientNormalization n)) ⟶ Spec (.of (reeQuotientNormalization n)) :=
  Spec.map (CommRingCat.ofHom
    (MulSemiringAction.toRingHom (ReeMatrixGroup n) (reeQuotientNormalization n) g⁻¹))

theorem reeQuotientNormalization_action_ring_square (n : ℕ) (g : ReeMatrixGroup n) :
    (algebraMap (reeQuotientNormalization n) (embeddedField n)).comp
      (MulSemiringAction.toRingHom (ReeMatrixGroup n) (reeQuotientNormalization n) g⁻¹) =
    (matrixFieldAction n g)⁻¹.toRingEquiv.toRingHom.comp
      (algebraMap (reeQuotientNormalization n) (embeddedField n)) := by
  apply RingHom.ext
  intro x
  change matrixFieldAction n g⁻¹ (x : embeddedField n) =
    (matrixFieldAction n g)⁻¹ (x : embeddedField n)
  exact congrArg (fun a : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n =>
    a (x : embeddedField n)) (map_inv (matrixFieldAction n) g)

set_option backward.isDefEq.respectTransparency false in
theorem reeQuotientNormalizationActionMap_generic (n : ℕ) (g : ReeMatrixGroup n) :
    Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientNormalization n) (embeddedField n))) ≫
      reeQuotientNormalizationActionMap n g =
    Spec.map (CommRingCat.ofHom (matrixFieldAction n g)⁻¹.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientNormalization n) (embeddedField n))) := by
  have h := congrArg (fun a => Spec.map (CommRingCat.ofHom a))
    (reeQuotientNormalization_action_ring_square n g)
  exact (Spec.map_comp
    (CommRingCat.ofHom (MulSemiringAction.toRingHom (ReeMatrixGroup n) (reeQuotientNormalization n) g⁻¹))
    (CommRingCat.ofHom (algebraMap (reeQuotientNormalization n) (embeddedField n)))).symm.trans
      (h.trans (Spec.map_comp
        (CommRingCat.ofHom (algebraMap (reeQuotientNormalization n) (embeddedField n)))
        (CommRingCat.ofHom (matrixFieldAction n g)⁻¹.toRingEquiv.toRingHom)))

theorem reeQuotientNormalizationChart_equivariant (n : ℕ) (g : ReeMatrixGroup n) :
    reeQuotientNormalizationActionMap n g ≫ reeQuotientNormalizationChart n =
      reeQuotientNormalizationChart n ≫ (matrixCurveAction n g).hom := by
  apply hom_eq_of_fraction_generic (.of (reeQuotientNormalization n)) (embeddedField n)
  let η := Spec.map (CommRingCat.ofHom
    (algebraMap (reeQuotientNormalization n) (embeddedField n)))
  let σ := Spec.map (CommRingCat.ofHom (matrixFieldAction n g)⁻¹.toRingEquiv.toRingHom)
  calc
    η ≫ (reeQuotientNormalizationActionMap n g ≫ reeQuotientNormalizationChart n) =
        (η ≫ reeQuotientNormalizationActionMap n g) ≫ reeQuotientNormalizationChart n :=
      (Category.assoc _ _ _).symm
    _ = (σ ≫ η) ≫ reeQuotientNormalizationChart n :=
      congrArg (fun a => a ≫ reeQuotientNormalizationChart n)
        (reeQuotientNormalizationActionMap_generic n g)
    _ = σ ≫ (η ≫ reeQuotientNormalizationChart n) := Category.assoc _ _ _
    _ = σ ≫ equationGenericPoint n :=
      congrArg (fun a => σ ≫ a) (reeQuotientNormalizationChart_generic n)
    _ = equationGenericPoint n ≫ (matrixCurveAction n g).hom := (matrixCurveAction_generic n g).symm
    _ = (η ≫ reeQuotientNormalizationChart n) ≫ (matrixCurveAction n g).hom :=
      congrArg (fun a => a ≫ (matrixCurveAction n g).hom) (reeQuotientNormalizationChart_generic n).symm
    _ = η ≫ (reeQuotientNormalizationChart n ≫ (matrixCurveAction n g).hom) := Category.assoc _ _ _

end Ree.RationalEquationField
