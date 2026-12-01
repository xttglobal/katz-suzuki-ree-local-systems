/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartEtaleLevels
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-! Base change along the same constant section lifts every étale
neighborhood functorially. Its restrictions back to the residue and
from one infinitesimal level to another are naturally compatible. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 1200000

def etaleBaseChange_identity (X : Scheme) : etaleBaseChange (𝟙 X) ≅ 𝟭 X.Etale := by
  refine NatIso.ofComponents (fun U => MorphismProperty.Over.isoMk (asIso (pullback.fst U.hom (𝟙 X))) (by change pullback.fst U.hom (𝟙 X) ≫ U.hom = pullback.snd U.hom (𝟙 X); simpa using (pullback.condition (f := U.hom) (g := 𝟙 X)))) ?_
  intro U V f
  apply MorphismProperty.Over.Hom.ext
  exact pullback.lift_fst _ _ _

variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "par" => chartUniformizer v c unit D π small
local notation "Idef" => Ideal.span {par}
local notation "lev" => boundedChartLevel v c unit D π small
local notation "reduction" => fun n => Spec.map (CommRingCat.ofHom (R := lev (n+1)) (S := D)
  (levelReduction red model π small n))
local notation "sectionM" => fun n => Spec.map (CommRingCat.ofHom (R := D) (S := lev (n+1))
  (levelResidueSection (v := v) (c := c) (unit := unit) (D := D) π small n))
local notation "lift" => residueEtaleLift (v := v) (c := c) (unit := unit) (D := D) π small

def residueEtaleLift_reduces (n : ℕ) :
    lift n ⋙ etaleBaseChange (reduction n) ≅ 𝟭 (Spec (.of D)).Etale :=
  (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) (reduction n) (sectionM n)
    (𝟙 _) (residueEtaleLift_composite red model π small n).symm).symm ≪≫ etaleBaseChange_identity _

include red model nz in
theorem residueEtaleLift_equivalence (invariance : EtaleNilInvariance) (n : ℕ) :
    (lift n).IsEquivalence := by
  letI := levelEtaleEquivalence red model π nz small invariance n
  letI := Functor.isEquivalence_of_iso (residueEtaleLift_reduces red model π small n).symm
  exact Functor.isEquivalence_of_comp_right (lift n) (etaleBaseChange (reduction n))

def chartLevelTransition (n m : ℕ) (h : n ≤ m) :
    Spec (.of (lev (n+1))) ⟶ Spec (.of (lev (m+1))) := Spec.map (CommRingCat.ofHom (R := lev (m+1)) (S := lev (n+1))
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h))))

def residueEtaleLift_transition (n m : ℕ) (h : n ≤ m) :
    lift n ≅ lift m ⋙ etaleBaseChange (chartLevelTransition (v := v) (c := c) (unit := unit) (D := D) π small n m h) := by
  apply MorphismProperty.Over.pullbackComp
  change sectionM n = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  rfl

end Katz.GaussChartSpecialization
