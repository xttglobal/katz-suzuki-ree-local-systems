/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AffinoidAlgebraicCoverLifting
import ChartSpecializationCohomology
import GaussChartBanachEtaleEquiv

/-! Both proper curves restrict to the same analytic chart. On the special
side a test gives the spectrum of its reduced integral ring. On the
generic side it gives the spectrum of its Tate ring. The two resulting
maps on ordinary cohomology have the same target. -/
noncomputable section
namespace Katz.Affinoid.TatePair
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 700000
variable (V : TatePair.{0})
def genericTestRings : Neighborhood V ⥤ CommRingCat where
  obj M := .of M.obj.right.ring
  map f := CommRingCat.ofHom f.hom.right.map
  map_id _ := rfl
  map_comp _ _ := rfl

variable {A : Type} [CommRing A] (h : A →+* V.ring)
def genericOnBasis : (Neighborhood V)ᵒᵖ ⥤ Over (Spec (.of A)) :=
  ((genericTestRings V).op ⋙ Scheme.Spec).toOver (Spec (.of A))
    (fun M => Spec.map (CommRingCat.ofHom (M.unop.obj.hom.map.comp h))) (by
      intro M N f
      change Spec.map (CommRingCat.ofHom f.unop.hom.right.map) ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact RingHom.ext fun x => RingHom.congr_fun (congrArg Hom.map (Under.w f.unop.hom)) (h x))

variable {B D : Type} [CommRing B] [CommRing D] (b : B →+* V.plus) (π : B) (s : D →+* B)
variable {X Y : Scheme.{0}} (j₀ : Spec (.of D) ⟶ X) (j₁ : Spec (.of A) ⟶ Y)
local notation "G₀" => formalReductionOnBasis V b π s
local notation "G₁" => genericOnBasis V h
local notation "J" => etaleTopology V
local notation "K(" P ")" => Scheme.etaleTopology.over P
local instance bigEtaleGrothendieck (Z : Scheme.{0}) : IsGrothendieckAbelian.{1} (Sheaf K(Z) Ab.{1}) := by
  have : EssentiallySmall.{1} (Over Z) := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
def specialProperOnBasis := G₀ ⋙ Over.map j₀
def genericProperOnBasis := G₁ ⋙ Over.map j₁
def specialProperRestriction [(formalReductionOnBasis V b π s).IsCocontinuous (etaleTopology V) (Scheme.etaleTopology.over (Spec (.of D)))] (Λ : Ab.{1}) (i : ℕ) :
    ((constantSheaf K(X) Ab.{1}).obj Λ).H.{1} i →+ ((constantSheaf J Ab.{1}).obj Λ).H.{1} i := by
  letI := isCocontinuous_comp G₀ (Over.map j₀) J K(Spec (.of D)) (L := K(X))
  exact Katz.AnalyticSite.geometricCohomology (G₀ ⋙ Over.map j₀) J K(X) Λ i
def genericProperRestriction [(genericOnBasis V h).IsCocontinuous (etaleTopology V) (Scheme.etaleTopology.over (Spec (.of A)))] (Λ : Ab.{1}) (i : ℕ) :
    ((constantSheaf K(Y) Ab.{1}).obj Λ).H.{1} i →+ ((constantSheaf J Ab.{1}).obj Λ).H.{1} i := by
  letI := isCocontinuous_comp G₁ (Over.map j₁) J K(Spec (.of A)) (L := K(Y))
  exact Katz.AnalyticSite.geometricCohomology (G₁ ⋙ Over.map j₁) J K(Y) Λ i

end Katz.Affinoid.TatePair
