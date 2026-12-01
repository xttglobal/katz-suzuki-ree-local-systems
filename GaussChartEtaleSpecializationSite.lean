/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AffinoidTestReduction
import GaussChartBanachPairObject
import GaussChartEtaleLevels
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-! On the affinoid étale basis of the generic fiber, take the sheaf
associated to specialization into a represented special-fiber scheme.
The presheaf is evaluated on the reduced integral ring of the test, not
on an unrelated algebraic test space. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Katz.Affinoid.TatePair
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {B D : Type} [CommRing B] [CommRing D] (V : TatePair.{0}) (b : B →+* V.plus) (π : B) (s : D →+* B)

def formalReductionOnBasis : (Neighborhood V)ᵒᵖ ⥤ Over (Spec (.of D)) :=
  (ObjectProperty.ι (fun M : Under V => StandardMap M.hom)).op ⋙ reductionToSpecial V b π s

abbrev specializationPresheaves : Over (Spec (.of D)) ⥤ ((Neighborhood V)ᵒᵖ)ᵒᵖ ⥤ Type 1 :=
  uliftYoneda.{1} ⋙ (Functor.whiskeringLeft _ _ _).obj (formalReductionOnBasis V b π s).op

def specializationRepresentables : Over (Spec (.of D)) ⥤ Sheaf (etaleTopology V) (Type 1) :=
  specializationPresheaves V b π s ⋙ presheafToSheaf _ _

theorem specializationRepresentables_leftExact : PreservesFiniteLimits (specializationRepresentables V b π s) := by
  unfold specializationRepresentables specializationPresheaves
  infer_instance

def specialEtaleGenericImage : (Spec (.of D)).Etale ⥤ Sheaf (etaleTopology V) (Type 1) :=
  Scheme.Etale.forget _ ⋙ specializationRepresentables V b π s
end Katz.Affinoid.TatePair

namespace Katz.GaussChartSpecialization
open Ladic Polynomial Katz.Affinoid Katz.Affinoid.TatePair
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

variable {L k A D : Type} [Field L] [Field k] [CommRing A] [Algebra L[X] A]
  [CommRing D] [Algebra k[X] D] [Module.Free k[X] D] [Module.Finite k[X] D]
  {v : Valuation L NNReal} {c : k →+* L} {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
  (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
  (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "B" => boundedConstantPullback v c unit D
local notation "V" => completedChartPair red model π nz small
local notation "ch" => canonicalChartModel v c a r A D unit red model
local notation "par" => chartUniformizer v c unit D π small
local notation "sectionR" => residueSection (v := v) (c := c) (unit := unit) (D := D)

def genericIntoPlus : B →+* (V).plus := by
  letI := (ch).generic.toAlgebra
  exact (ch).generic.codRestrict (V).plus (fun x => isIntegral_algebraMap (x := x))

local notation "iB" => genericIntoPlus red model π nz small
/-- The specialization on a test pair agrees on every bounded section
with the original quotient of the formal model, including arbitrary
ramified (non-valuation-field) test rings. -/
theorem chartTestReduction_square (M : Under V) :
    (testResidueMap V iB par sectionR M).comp (ch).reduce =
      (Ideal.Quotient.mk _).comp ((Hom.plusMap M.hom).comp iB) :=
  testResidueMap_square _ _ _ _ _ (residueSection_splits red model)
    (canonicalChart_ker_le_radical red model π nz small) M

def chartSpecialEtaleImage : (Spec (.of D)).Etale ⥤ Sheaf (etaleTopology V) (Type 1) :=
  specialEtaleGenericImage V iB par sectionR

end Katz.GaussChartSpecialization
