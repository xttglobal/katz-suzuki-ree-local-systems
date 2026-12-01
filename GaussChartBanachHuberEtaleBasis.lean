/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachNativeComparison
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

/-! Comparison with the usual étale site of an affinoid adic space.

Huber, *A generalization of formal schemes and rigid analytic varieties*,
Proposition 2.1(i), gives full faithfulness of Spa on complete sheafy
pairs. Huber, *Étale cohomology of rigid analytic varieties and adic
spaces*, Lemma 2.2.8, gives local open–finite étale–open factorizations
for analytic spaces locally of finite type over a nonarchimedean field.
Rational subsets form an affinoid basis. The only geometric inputs
below are this pointwise affinoid chart condition, the identification of
points and maps, and the usual jointly surjective étale covering rule.
Equality of topologies and equivalence of sheaves follow in Lean. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite Katz.Affinoid Affinoid.TatePair
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option autoImplicit false
set_option quotPrecheck false
variable {D : Type 1} [Category.{0} D] (M : TatePair.{0})
variable (K : GrothendieckTopology D) (spa : (Neighborhood M)ᵒᵖ ⥤ D) (pt : D ⥤ Type)

/-- The affine chart and point content of the ordinary étale site.
Every object of the ambient small site is étale over the fixed base. -/
structure HuberEtaleAffineCharts (M : TatePair.{0}) (K : GrothendieckTopology D)
    (spa : (Neighborhood M)ᵒᵖ ⥤ D) (pt : D ⥤ Type) where
  affinePoints (X : (Neighborhood M)ᵒᵖ) : X.unop.obj.right.points ≃ pt.obj (spa.obj X)
  affineMap {X Y : (Neighborhood M)ᵒᵖ} (f : X ⟶ Y) (x : X.unop.obj.right.points) :
    affinePoints Y (Hom.points f.unop.hom.right x) = pt.map (spa.map f) (affinePoints X x)
  charts (Y : D) (y : pt.obj Y) :
    ∃ (X : (Neighborhood M)ᵒᵖ) (f : spa.obj X ⟶ Y), y ∈ Set.range (pt.map f)
  covers (Y : D) (S : Sieve Y) : S ∈ K Y ↔
    ∀ y : pt.obj Y, ∃ (Z : D) (g : Z ⟶ Y), S g ∧ y ∈ Set.range (pt.map g)

variable (info : Katz.AnalyticSite.HuberEtaleAffineCharts M K spa pt)
include info

theorem spaEtale_coverDense : spa.IsCoverDense K := by
  exact ⟨fun Y => (info.covers Y _).mpr fun y =>
    let ⟨X,f,hx⟩ := info.charts Y y
    ⟨_,f,Presieve.in_coverByImage spa f,hx⟩⟩

private theorem spa_pushforward_iff_points {X : (Neighborhood M)ᵒᵖ} (S : Sieve X) :
    S.functorPushforward spa ∈ K (spa.obj X) ↔ S.arrows ∈ etalePrecoverage M X := by
  rw [info.covers]
  constructor
  · intro cover x
    obtain ⟨Z,g,⟨Y,f,k,hf,hk⟩,w,hw⟩ := cover (info.affinePoints X x)
    let z := (info.affinePoints Y).symm (pt.map k w)
    refine ⟨Y,f,hf,z,(info.affinePoints X).injective ?_⟩
    rw [info.affineMap,Equiv.apply_symm_apply]
    change (pt.map k ≫ pt.map (spa.map f)) w = _
    rw [← pt.map_comp,← hk]
    exact hw
  · intro cov x
    obtain ⟨Y,f,hf,z,hz⟩ := cov ((info.affinePoints X).symm x)
    refine ⟨_,spa.map f,S.image_mem_functorPushforward spa hf,info.affinePoints Y z,?_⟩
    rw [← info.affineMap,hz,Equiv.apply_symm_apply]

/-- The topology induced by the geometrically realized affine charts is
exactly the topology of jointly surjective standard maps. -/
theorem spaEtale_inducedTopology [spa.Full] [spa.Faithful] :
    spa.inducedTopology K = etaleTopology M := by
  letI := spaEtale_coverDense M K spa pt info
  apply le_antisymm
  · intro X S hS
    have h := (spa_pushforward_iff_points M K spa pt info S).mp
      ((Functor.mem_inducedTopology_iff_of_isCoverDense spa K S).mp hS)
    change S ∈ (etalePrecoverage M).toGrothendieck X
    simpa only [Sieve.generate_sieve] using Precoverage.generate_mem_toGrothendieck h
  · apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
    intro X R hR
    rw [GrothendieckTopology.mem_toPrecoverage_iff,Functor.mem_inducedTopology_iff_of_isCoverDense,
      spa_pushforward_iff_points M K spa pt info]
    intro x
    obtain ⟨Y,f,hf,hx⟩ := hR x
    exact ⟨Y,f,Sieve.le_generate R Y f hf,hx⟩

theorem spaEtale_denseSubsite [spa.Full] [spa.Faithful] : spa.IsDenseSubsite (etaleTopology M) K := by
  letI := spaEtale_coverDense M K spa pt info
  rw [← spaEtale_inducedTopology M K spa pt info]
  infer_instance

/-- The comparison is by restriction of ordinary étale sheaves to Spa
of the standard affinoid neighborhoods of the concrete base pair. -/
def spaEtale_sheafEquiv [spa.Full] [spa.Faithful] (A : Type*) [Category* A] [∀ X, HasLimitsOfShape (StructuredArrow X spa.op) A] :
    Sheaf K A ≌ Sheaf (etaleTopology M) A := by
  letI := spaEtale_denseSubsite M K spa pt info
  exact (Functor.IsDenseSubsite.sheafEquiv (etaleTopology M) K spa A).symm

end Katz.AnalyticSite
