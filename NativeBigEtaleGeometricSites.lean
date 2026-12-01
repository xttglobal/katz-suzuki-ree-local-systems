/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ChartGeometricCohomologyFunctoriality
import Ladic.ProetaleOpenTorsorRestriction

/-! The canonical map from the big étale site to finite constant
pro-étale cohomology is pulled back along the forgetful functor. Base
change along the inverse of a scheme automorphism gives the natural
change of weakly étale tests over the original base. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
set_option Elab.async false
local instance siteGrothendieck {D : Type 1} [Category.{0} D] (J : GrothendieckTopology D) : IsGrothendieckAbelian.{1} (Sheaf J Ab.{1}) := by
  have : EssentiallySmall.{1} D := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
variable (P : Scheme.{0})
local notation "J" => ProEt.topology P
local notation "K" => Scheme.etaleTopology.over P
local notation "G" => ProEt.forget P
instance proetaleForgetBigEtale_cocontinuous : (ProEt.forget P).IsCocontinuous (ProEt.topology P) (Scheme.etaleTopology.over P) := by
  have h : (G).IsCocontinuous J (proetaleTopology.over P) := by
    rw [show J = (G).restrictedTopology (proetaleTopology.over P) from
      MorphismProperty.toGrothendieck_comap_forget_eq_restrictedTopology proetalePrecoverage proetalePrecoverage_le_precoverage_weaklyEtale]
    infer_instance
  exact ⟨fun {U S} hS => h.cover_lift (etaleTopology_le_proetaleTopology _ hS)⟩

variable {P} {Q : Scheme.{0}} (j : Q ⟶ P) [WeaklyEtale j]

def proetaleForgetMapIso : proetaleCompose j ⋙ ProEt.forget P ≅ ProEt.forget Q ⋙ Over.map j := Iso.refl _

theorem bigEtaleToProetale_geometric_naturality (Λ : Ab.{1}) (i : ℕ)
    (x : ((constantSheaf K Ab.{1}).obj Λ).H.{1} i) :
    geometricCohomology (ProEt.forget Q) (ProEt.topology Q) (Scheme.etaleTopology.over Q) Λ i
        (geometricCohomology (Over.map j) (Scheme.etaleTopology.over Q) K Λ i x) =
      geometricCohomology (proetaleCompose j) (ProEt.topology Q) J Λ i (geometricCohomology G J K Λ i x) := by
  letI := isCocontinuous_comp (ProEt.forget Q) (Over.map j) (ProEt.topology Q) (Scheme.etaleTopology.over Q) (L := K)
  letI := isCocontinuous_comp (proetaleCompose j) G (ProEt.topology Q) J (L := K)
  rw [← geometricCohomology_comp,← geometricCohomology_comp]
  exact geometricCohomology_congr (ProEt.topology Q) K (proetaleForgetMapIso j) Λ i x

end Katz.AnalyticSite
