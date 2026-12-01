/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeRankOneLocalTrivializations

/-! Singleton local bases glue over an arbitrary Zariski open cover. The
refined cover consists of the images of the local basis opens. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  TopologicalSpace
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- A singleton local basis gives the structural-module trivialization
on the corresponding open subscheme. -/
def schemeRankOneLocalBasisUnitIso {X : Scheme.{u}} (M : X.Modules)
    (q : M.LocalGeneratorsData.{u}) [q.IsLocallyFreeData]
    (hI : ∀ i, (q.generators i).I = PUnit.{u + 1}) (i : q.I) :
    M.restrict (Scheme.Opens.ι (X := X) (q.X i)) ≅
      SheafOfModules.unit (Scheme.Opens.toScheme (X := X) (q.X i)).ringCatSheaf := by
  let e : M.over (q.X i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (q.X i)) :=
    (asIso (q.generators i).π).symm ≪≫
      eqToIso (congrArg (fun T : Type u =>
        SheafOfModules.free (R := X.ringCatSheaf.over (q.X i)) T) (hI i)) ≪≫
      sheafFreePUnitIsoUnit (X.ringCatSheaf.over (q.X i))
  exact ((Scheme.Modules.overFunctorEquiv (X := X) (q.X i)).app M).symm ≪≫
    (Scheme.Modules.overEquiv (X := X) (q.X i)).functor.mapIso e ≪≫
      Opens.sheafOfModulesEquivOverUnit (X := X.toTopCat) (q.X i) X.ringCatSheaf

/-- A trivialization on an open of an open gives a trivialization on its
image open in the original scheme. -/
def schemeNestedOpenUnitIso {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (V : U.toScheme.Opens)
    (e : (M.restrict U.ι).restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf) :
    M.restrict (U.ι ''ᵁ V).ι ≅ SheafOfModules.unit (U.ι ''ᵁ V).toScheme.ringCatSheaf := by
  let k := (U.ι.isoImage V).inv
  exact ((Scheme.Modules.restrictFunctorCongr (U.ι.isoImage_inv_ι V).symm).app M) ≪≫
    (Scheme.Modules.restrictFunctorComp k (V.ι ≫ U.ι)).app M ≪≫
    (Scheme.Modules.restrictFunctor k).mapIso
      ((Scheme.Modules.restrictFunctorComp V.ι U.ι).app M ≪≫ e) ≪≫
    Scheme.Modules.restrictUnitIso k

/-- Refining every member of an open cover by an open cover still covers
the scheme. This topological calculation is independent of module data. -/
theorem schemeNestedOpenCover {X : Scheme.{u}} {I : Type u}
    (U : I → X.Opens) (hU : IsOpenCover U) {J : I → Type u}
    (V : ∀ i, J i → (U i).toScheme.Opens) (hV : ∀ i, IsOpenCover (V i)) :
    IsOpenCover (fun j : Σ i, J i => (U j.1).ι ''ᵁ V j.1 j.2) := by
  change (⨆ j : Σ i, J i, (U j.1).ι ''ᵁ V j.1 j.2) = ⊤
  rw [iSup_sigma]
  refine (iSup_congr (fun i => ?_)).trans hU
  change (⨆ a : J i, (U i).ι ''ᵁ V i a) = U i
  exact ((U i).ι.image_iSup (V i)).symm.trans
    ((congrArg (fun W : (U i).toScheme.Opens => (U i).ι ''ᵁ W) (hV i)).trans
      (U i).ι_image_top)

/-- Refine a cover by the local singleton-basis covers. The resulting data
remains rank one and requires no global finiteness. -/
theorem schemeRankOneLocalGenerators_glue {X : Scheme.{u}} (M : X.Modules)
    {I : Type u} (U : I → X.Opens) (hU : IsOpenCover U)
    (q : ∀ i, (M.restrict (U i).ι).LocalGeneratorsData.{u})
    (hq : ∀ i, (q i).IsLocallyFreeData)
    (hI : ∀ i a, ((q i).generators a).I = PUnit.{u + 1}) :
    ∃ Q : M.LocalGeneratorsData.{u}, Q.IsLocallyFreeData ∧
      ∀ i, (Q.generators i).I = PUnit.{u + 1} := by
  let J := Σ i : I, (q i).I
  let W : J → X.Opens := fun j => (U j.1).ι ''ᵁ (q j.1).X j.2
  have hW : IsOpenCover W := schemeNestedOpenCover U hU
    (fun i => (q i).X)
    (fun i => (Opens.coversTop_iff ((U i).toScheme : Type u) (q i).X).mp (q i).coversTop)
  let e (j : J) : M.restrict (W j).ι ≅ SheafOfModules.unit (W j).toScheme.ringCatSheaf := by
    letI : (q j.1).IsLocallyFreeData := hq j.1
    exact schemeNestedOpenUnitIso M (U j.1) ((q j.1).X j.2)
      (schemeRankOneLocalBasisUnitIso (M.restrict (U j.1).ι) (q j.1) (hI j.1) j.2)
  exact ⟨schemeRankOneLocalGenerators M W hW e,
    schemeRankOneLocalGenerators_isLocallyFreeData M W hW e,
    schemeRankOneLocalGenerators_basis M W hW e⟩

/-- Rank-one local freeness is local for the Zariski open topology, stated
using singleton local bases on every member of the cover. -/
theorem scheme_exists_rankOneLocalGenerators_of_openCover
    {X : Scheme.{u}} (M : X.Modules) {I : Type u}
    (U : I → X.Opens) (hU : IsOpenCover U)
    (hM : ∀ i, ∃ q : (M.restrict (U i).ι).LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ ∀ a, (q.generators a).I = PUnit.{u + 1}) :
    ∃ q : M.LocalGeneratorsData.{u}, q.IsLocallyFreeData ∧
      ∀ a, (q.generators a).I = PUnit.{u + 1} := by
  choose q hq hI using hM
  exact schemeRankOneLocalGenerators_glue M U hU q hq hI

theorem scheme_isLocallyFree_of_openCover_rankOne
    {X : Scheme.{u}} (M : X.Modules) {I : Type u}
    (U : I → X.Opens) (hU : IsOpenCover U)
    (hM : ∀ i, ∃ q : (M.restrict (U i).ι).LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ ∀ a, (q.generators a).I = PUnit.{u + 1}) :
    M.IsLocallyFree := by
  obtain ⟨q, hq, _⟩ := scheme_exists_rankOneLocalGenerators_of_openCover M U hU hM
  letI : q.IsLocallyFreeData := hq
  exact q.isLocallyFree

end Ladic
