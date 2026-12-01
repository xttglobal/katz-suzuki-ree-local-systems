/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeRankOneLocalGluing

/-! Rank-one local bases descend through a scheme isomorphism. The cover
and its trivializations are transported through geometric image opens,
retaining singleton local bases. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Transport a local structural trivialization through the image of an
open under an open immersion. -/
def schemeOpenImmersionImageUnitIso {X Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (V : Y.Opens)
    (e : (M.restrict j).restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf) :
    M.restrict (j ''ᵁ V).ι ≅ SheafOfModules.unit (j ''ᵁ V).toScheme.ringCatSheaf := by
  let k := (j.isoImage V).inv
  exact ((Scheme.Modules.restrictFunctorCongr (j.isoImage_inv_ι V).symm).app M) ≪≫
    (Scheme.Modules.restrictFunctorComp k (V.ι ≫ j)).app M ≪≫
    (Scheme.Modules.restrictFunctor k).mapIso
      ((Scheme.Modules.restrictFunctorComp V.ι j).app M ≪≫ e) ≪≫
    Scheme.Modules.restrictUnitIso k

/-- A singleton local basis on the restriction along a scheme isomorphism
gives a singleton local basis on the original scheme. -/
theorem scheme_rankOneLocalGenerators_of_restrictIso {X Y : Scheme.{u}}
    (j : Y ⟶ X) [IsIso j] (M : X.Modules)
    (hM : ∃ q : (M.restrict j).LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ ∀ i, (q.generators i).I = PUnit.{u+1}) :
    ∃ q : M.LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ ∀ i, (q.generators i).I = PUnit.{u+1} := by
  obtain ⟨q, hq, hI⟩ := hM
  letI : q.IsLocallyFreeData := hq
  let W : q.I → X.Opens := fun i => j ''ᵁ q.X i
  have hW : IsOpenCover W := by
    have hqX : (⨆ i, q.X i) = ⊤ :=
      (Opens.coversTop_iff (Y : Type u) q.X).mp q.coversTop
    change (⨆ i, j ''ᵁ q.X i) = ⊤
    exact (j.image_iSup q.X).symm.trans
      ((congrArg (fun V : Y.Opens => j ''ᵁ V) hqX).trans
        (j.image_top_eq_opensRange.trans j.opensRange_of_isIso))
  let e (i : q.I) : M.restrict (W i).ι ≅
      SheafOfModules.unit (W i).toScheme.ringCatSheaf :=
    schemeOpenImmersionImageUnitIso j M (q.X i)
      (schemeRankOneLocalBasisUnitIso (M.restrict j) q hI i)
  exact ⟨schemeRankOneLocalGenerators M W hW e,
    schemeRankOneLocalGenerators_isLocallyFreeData M W hW e,
    schemeRankOneLocalGenerators_basis M W hW e⟩

end Ladic
