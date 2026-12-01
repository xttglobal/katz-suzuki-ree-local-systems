/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachHuberEtaleBasis
import GaussChartEtaleSpecializationSite

/-! The affinoid part of the locally étale adic site. A point of the
source has an affinoid rational neighborhood on which the structure map
is standard. Rational restrictions and finite étale maps use the
completed affinoid rings and their integral subrings.

Huber, *Étale cohomology of rigid analytic varieties and adic spaces*,
Lemma 2.2.8, gives the local description for analytic spaces locally of
finite type over the ground field. The affinoid basis here uses points
of Spa. Comparison with the Berkovich étale topos is a separate theorem
(Huber, §8.3; Berkovich, *Vanishing cycles for formal schemes*, §3). -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory Opposite Katz.Affinoid TatePair AlgebraicGeometry
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

def LocallyStandard {A B : TatePair.{0}} (f : A ⟶ B) : Prop :=
  ∀ x : B.points, ∃ (T : TatePair.{0}) (j : B ⟶ T),
    (IsIso j ∨ RationalMap j) ∧ x ∈ Set.range (Hom.points j) ∧ StandardMap (f ≫ j)

def standard_locallyStandard {A B : TatePair.{0}} {f : A ⟶ B} (hf : StandardMap f) :
    LocallyStandard f := by
  intro x
  exact ⟨B,𝟙 B,Or.inl inferInstance,⟨x,rfl⟩,by simpa using hf⟩

variable (A : TatePair.{0})
abbrev localAffinoidEtale := (ObjectProperty.FullSubcategory (fun U : Under A => LocallyStandard U.hom))ᵒᵖ
abbrev standardIntoLocalEtale : (Neighborhood A)ᵒᵖ ⥤ localAffinoidEtale A :=
  (ObjectProperty.ιOfLE (P := fun U : Under A => StandardMap U.hom)
    (P' := fun U : Under A => LocallyStandard U.hom) (fun _ h => standard_locallyStandard h)).op

def localAffinoidPoints : localAffinoidEtale A ⥤ Type where
  obj U := U.unop.obj.right.points
  map f := TypeCat.ofHom (Hom.points f.unop.hom.right)
  map_id _ := rfl
  map_comp _ _ := rfl

local notation "F" => standardIntoLocalEtale A
local notation "pt" => localAffinoidPoints A

theorem localAffinoidEtale_chart (U : localAffinoidEtale A) (x : (pt).obj U) :
    ∃ (V : (Neighborhood A)ᵒᵖ) (g : (F).obj V ⟶ U), x ∈ Set.range ((pt).map g) := by
  obtain ⟨T,j,_,mem,hj⟩ := U.unop.property x
  let V : Neighborhood A := ⟨Under.mk (U.unop.obj.hom ≫ j),hj⟩
  let g : (F).obj (op V) ⟶ U := (ObjectProperty.homMk (Under.homMk j rfl)).op
  exact ⟨op V,g,mem⟩

def localAffinoidPrecoverage : Precoverage (localAffinoidEtale A) where
  coverings U R := ∀ x : (pt).obj U, ∃ (T : localAffinoidEtale A) (j : T ⟶ U),
    R j ∧ x ∈ Set.range ((pt).map j)

/-- The full and faithful inclusion of standard tests covers every
locally étale affinoid in the jointly surjective topology. -/
theorem standardIntoLocal_coverDense : (F).IsCoverDense (localAffinoidPrecoverage A).toGrothendieck := by
  constructor
  intro U
  let S := Sieve.coverByImage (F) U
  have h : S.arrows ∈ localAffinoidPrecoverage A U := by
    intro x
    obtain ⟨V,g,hx⟩ := localAffinoidEtale_chart A U x
    exact ⟨_,g,Presieve.in_coverByImage (F) g,hx⟩
  simpa only [Sieve.generate_sieve] using Precoverage.generate_mem_toGrothendieck h

variable (K : GrothendieckTopology (localAffinoidEtale A))
variable (covers : ∀ (U : localAffinoidEtale A) (S : Sieve U), S ∈ K U ↔ S.arrows ∈ localAffinoidPrecoverage A U)

include covers in
/-- With the étale cover rule for the ambient affinoid site, the
basis computes its exact Grothendieck topology. -/
theorem standardIntoLocal_denseSubsite : (F).IsDenseSubsite (etaleTopology A) K := by
  let h : HuberEtaleAffineCharts A K (F) (pt) := {
    affinePoints := fun _ => Equiv.refl _
    affineMap := fun _ _ => rfl
    charts := localAffinoidEtale_chart A
    covers := covers }
  exact spaEtale_denseSubsite A K (F) (pt) h

variable {B D : Type} [CommRing B] [CommRing D] (b : B →+* A.plus) (π : B) (s : D →+* B)

def localEtaleReduction : localAffinoidEtale A ⥤ Over (Spec (.of D)) :=
  (ObjectProperty.ι (fun M : Under A => LocallyStandard M.hom)).op ⋙ reductionToSpecial A b π s

/-- The reduction on standard affinoids is the restriction of the same
geometric ring map on every locally étale affinoid. -/
def localEtaleReduction_on_standard : (F) ⋙ localEtaleReduction A b π s ≅ formalReductionOnBasis A b π s :=
  Iso.refl _

end Katz.AnalyticSite
