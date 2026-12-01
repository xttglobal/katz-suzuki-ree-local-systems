/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianStrictLocalSite
import ReeGaussianTorsorChart
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

/-! Faithful comparison of the specialization pullback on the standard
affinoid charts and on the full affinoid part of the locally étale site.
The argument applies to every abelian coefficient and every degree. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite Katz.Affinoid TatePair AlgebraicGeometry
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
local instance denseGroth (A : Type 1) [Category.{0} A] (T : GrothendieckTopology A) :
    IsGrothendieckAbelian.{1} (Sheaf T Ab.{1}) := by
  have : EssentiallySmall.{1} A := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

section Sites
variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    (u : C ⥤ D) (v : D ⥤ E) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (H : GrothendieckTopology E) [u.IsDenseSubsite J K]

theorem dense_composite_cocontinuous [(u ⋙ v).IsCocontinuous J H] : v.IsCocontinuous K H := by
  constructor
  intro U S hS
  letI := Functor.IsDenseSubsite.isCoverDense J K u
  apply K.transitive (u.is_cover_of_isCoverDense K U)
  rintro Z f ⟨⟨T,l,g,rfl⟩⟩
  rw [Sieve.pullback_comp]
  apply K.pullback_stable
  let P := (S.functorPullback v).pullback g
  have r : (S.pullback (v.map g)).functorPullback (u ⋙ v) = P.functorPullback u := by
    ext Y k
    change S (v.map (u.map k) ≫ v.map g) ↔ S (v.map (u.map k ≫ g))
    rw [Functor.map_comp]
  have hr : P.functorPullback u ∈ J T := r ▸ (u ⋙ v).cover_lift J H (H.pullback_stable (v.map g) hS)
  apply K.superset_covering ((Sieve.functorPushforward_le_iff_le_functorPullback u _ P).mpr le_rfl)
  exact Functor.IsDenseSubsite.functorPushforward_mem_iff.mpr hr

theorem dense_geometricCohomology_zero_iff (Λ : Ab.{1}) (i : ℕ) (x : ((constantSheaf K Ab.{1}).obj Λ).H.{1} i) :
    geometricCohomology u J K Λ i x = 0 ↔ x = 0 := by
  rw [geometricTorsionLiteral_zero_iff]
  let R := u.sheafPushforwardContinuous Ab.{1} J K
  letI : R.Additive := { map_add := by intros; rfl }
  let h := R.mapExt_bijective_of_preservesInjectiveObjects ((constantSheaf K Ab.{1}).obj (AddCommGrpCat.of (ULift.{1} ℤ))) ((constantSheaf K Ab.{1}).obj Λ) i
  exact ⟨fun e => h.injective (e.trans (map_zero _).symm),fun e => by rw [e]; exact map_zero (R.mapExtAddHom _ _ i)⟩

theorem dense_geometricCohomology_comp_kernel [(u ⋙ v).IsCocontinuous J H] [v.IsCocontinuous K H]
    (Λ : Ab.{1}) (i : ℕ) (x : ((constantSheaf H Ab.{1}).obj Λ).H.{1} i) :
    geometricCohomology (u ⋙ v) J H Λ i x = 0 ↔ geometricCohomology v K H Λ i x = 0 :=
  (geometricCohomology_comp_zero_iff u v J K H Λ i x).trans (dense_geometricCohomology_zero_iff u J K Λ i _)
end Sites

variable {L : Type} [Field L] {v : Valuation L NNReal} (A : TatePair.{0}) (u : L →+* A.ring)
    (geo : StrictEtaleGeometry v) (sa : Strict v A u)
    {B D : Type} [CommRing B] [CommRing D] (b : B →+* A.plus) (π : B) (s : D →+* B)
local notation "F" => standardIntoStrictLocal A u geo sa
local notation "J" => etaleTopology A
local notation "K" => (pointwisePrecoverage (strictLocallyEtalePoints (v := v) A u)).toGrothendieck
local notation "H" => Scheme.etaleTopology.over (Spec (.of D))
local notation "G" => formalReductionOnBasis A b π s
def strictAffinoidEtaleReduction : strictLocallyEtale (v := v) A u ⥤ Over (Spec (.of D)) :=
  (ObjectProperty.ι (strictLocallyEtaleProperty v A u)).op ⋙ reductionToSpecial A b π s
local notation "R" => strictAffinoidEtaleReduction (v := v) A u b π s
include geo sa in
theorem strictAffinoidEtaleReduction_cocontinuous (b : B →+* A.plus) (π : B) (s : D →+* B)
    (gc : (formalReductionOnBasis A b π s).IsCocontinuous (etaleTopology A) (Scheme.etaleTopology.over (Spec (.of D)))) :
    (strictAffinoidEtaleReduction (v := v) A u b π s).IsCocontinuous K H := by
  letI := standardIntoStrictLocal_dense A u geo sa
  let R' := strictAffinoidEtaleReduction (v := v) A u b π s
  letI : ((F) ⋙ R').IsCocontinuous J H := gc
  exact dense_composite_cocontinuous (F) R' J K H

include geo sa in
theorem standardEtale_specialization_kernel (b : B →+* A.plus) (π : B) (s : D →+* B)
    [gc : (formalReductionOnBasis A b π s).IsCocontinuous (etaleTopology A) (Scheme.etaleTopology.over (Spec (.of D)))]
    [ac : (strictAffinoidEtaleReduction (v := v) A u b π s).IsCocontinuous K H]
    (Λ : Ab.{1}) (i : ℕ) (x : ((constantSheaf H Ab.{1}).obj Λ).H.{1} i) :
    geometricCohomology (formalReductionOnBasis A b π s) J H Λ i x = 0 ↔
      geometricCohomology (strictAffinoidEtaleReduction (v := v) A u b π s) K H Λ i x = 0 := by
  letI := standardIntoStrictLocal_dense A u geo sa
  let R' := strictAffinoidEtaleReduction (v := v) A u b π s
  letI : ((F) ⋙ R').IsCocontinuous J H := gc
  exact dense_geometricCohomology_comp_kernel (F) R' J K H Λ i x

end Katz.AnalyticSite
