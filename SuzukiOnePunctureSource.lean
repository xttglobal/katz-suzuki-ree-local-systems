/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOuterLocalization
import ReeCohomologySinglePuncture
import FiniteCompactCohomology
import FiniteCompactBoundary
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Localization for a finite disjoint union with one closed point
removed in each component. The map is the forget-supports map. -/
noncomputable section
namespace Suzuki
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
open Katz.FiniteBoundary Katz.FiniteCompact Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000

theorem onePunctureLocalization (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E]
    [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] : OnePunctureLocalization ℓ E := by
  classical
  intro k _ _ _ I _ C U p _ z j _ boundary
  letI : Fintype I := Fintype.ofFinite I
  let P := fun _ : I => C
  let inc := fun i : I => Sigma.ι P i
  let v := fun i : I => pullback.snd j (inc i)
  have complement (i : I) : (Set.range (v i))ᶜ = {z} := by
    rw [show Set.range (v i) = _ from IsOpenImmersion.range_pullbackSnd j (inc i)]
    ext x
    change Sigma.ι P i x ∈ (Set.range j)ᶜ ↔ x = z
    rw [boundary]
    constructor
    · rintro ⟨i',h⟩
      exact (congrArg (fun t : Σ _ : I, C => t.2) ((sigmaι_eq_iff P i' i z x).mp h)).symm
    · rintro rfl
      exact ⟨i,rfl⟩
  have bij (i : I) : Function.Bijective (compactToProperHOne E (v i)) := by
    have closed : IsClosed ({z} : Set C) := by
      rw [← complement i]
      exact (v i).isOpenEmbedding.isOpen_range.isClosed_compl
    let r := pointOfClosedPoint p z closed
    apply singlePoint_compactToProper_bijective E (v i) p r (pointOfClosedPoint_comp p z closed)
    rw [complement]
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact pointOfClosedPoint_apply p z closed a
    · rintro rfl
      exact ⟨IsLocalRing.closedPoint k,pointOfClosedPoint_apply p _ closed _⟩
  let M := SheafOfModules.unit (largeCoefficientRing (∐ P) E)
  let D := largeCoefficientOpenBoundarySequence E j M
  let G := largeCoefficientGlobalCohomology E C 1
  let F := fun i : I => largeCoefficientPullback E (inc i)
  let u := fun i : I => largeCoefficientPullbackUnitIso E (inc i)
  have onComponent (i : I) : Function.Bijective (G.map ((F i).map D.f)) := by
    let L := largeCoefficientOpenExtension E (v i)
    let R := largeCoefficientOpenRestriction E (v i)
    let adj := largeCoefficientOpenExtensionAdjunction E (v i)
    let h := IsPullback.of_hasPullback j (inc i)
    let e := boundaryRestrictionIso E _ _ _ _ h M
    let iso := e ≪≫ L.mapIso (R.mapIso (u i))
    let N := SheafOfModules.unit (largeCoefficientRing C E)
    let c := (largeCoefficientOpenBoundarySequence E (v i) N).f
    have eq : iso.hom ≫ c = (F i).map D.f ≫ (u i).hom := by
      have nat := adj.counit.naturality (u i).hom
      change L.map (R.map (u i).hom) ≫ c = adj.counit.app _ ≫ (u i).hom at nat
      change (e.hom ≫ L.map (R.map (u i).hom)) ≫ c = _
      rw [Category.assoc,nat,← Category.assoc]
      exact congrArg (· ≫ (u i).hom) (boundaryRestriction_counit E _ _ _ _ h M)
    have eq' : (F i).map D.f = iso.hom ≫ c ≫ (u i).inv := by
      rw [← Category.assoc,eq,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    rw [eq',G.map_comp,G.map_comp]
    exact (ConcreteCategory.bijective_of_isIso (G.map (u i).inv)).comp
      ((bij i).comp (ConcreteCategory.bijective_of_isIso (G.map iso.hom)))
  let cols := cohomologyCoordinates E P 1 D.X₁
  refine ⟨?_, ⟨cols.trans (LinearEquiv.piCongrRight (fun i =>
    (LinearEquiv.ofBijective (G.map ((F i).map D.f)).hom (onComponent i)).trans
      (G.mapIso (u i)).toLinearEquiv))⟩⟩
  intro x y eq
  apply cols.injective
  funext i
  apply (onComponent i).injective
  exact ((cohomologyCoordinates_naturality E P 1 D.f x i).symm.trans
    (congrArg (fun t => cohomologyCoordinates E P 1 M t i) eq)).trans
      (cohomologyCoordinates_naturality E P 1 D.f y i)

end Suzuki
