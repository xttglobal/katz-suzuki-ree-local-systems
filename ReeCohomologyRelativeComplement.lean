/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyClosedStrata
import ReeCohomologyNestedSupports

/-! Enlarging an open set is an isomorphism of extension-by-zero sheaves
away from the added closed complement. The proof compares their sheaf
counits on the Cartesian intersection with that open. -/
noncomputable section
namespace Katz.FiniteBoundary
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
  {W V P : Scheme} (i : W ⟶ V) [IsOpenImmersion i] (j : V ⟶ P) [IsOpenImmersion j]

theorem pullbackCounit (M : SheafOfModules.{1} (largeCoefficientRing P E)) :
    IsIso ((largeCoefficientPullback E j).map (largeCoefficientOpenBoundarySequence E j M).f) := by
  let a := largeCoefficientOpenExtensionAdjunction E j
  haveI : IsIso ((largeCoefficientOpenRestriction E j).map (largeCoefficientOpenBoundarySequence E j M).f) :=
    inferInstanceAs (IsIso ((largeCoefficientOpenRestriction E j).map (a.counit.app M)))
  exact (NatIso.isIso_map_iff (largeCoefficientOpenRestrictionIsoPullback E j) _).mp inferInstance

theorem pullbackCounitOn {Z : Scheme} (z : Z ⟶ V)
    (M : SheafOfModules.{1} (largeCoefficientRing P E)) :
    IsIso ((largeCoefficientPullback E (z ≫ j)).map (largeCoefficientOpenBoundarySequence E j M).f) := by
  letI := pullbackCounit E j M
  let t := largeCoefficientPullbackCompIso E z j
  haveI : IsIso ((largeCoefficientPullback E j ⋙ largeCoefficientPullback E z).map
    (largeCoefficientOpenBoundarySequence E j M).f) := inferInstanceAs
      (IsIso ((largeCoefficientPullback E z).map ((largeCoefficientPullback E j).map _)))
  exact (NatIso.isIso_map_iff t _).mp inferInstance

private theorem isoOnOpen (M : SheafOfModules.{1} (largeCoefficientRing P E)) :
    IsIso ((largeCoefficientPullback E (i ≫ j)).map (includeSupports E i j M)) := by
  let A := largeCoefficientPullback E (i ≫ j)
  let k := (largeCoefficientOpenBoundarySequence E j M).f
  haveI : IsIso (A.map k) := pullbackCounitOn E j i M
  have h := congrArg A.map (includeSupports_counit E i j M)
  rw [A.map_comp] at h
  haveI : IsIso (A.map (includeSupports E i j M) ≫ A.map k) := h ▸ pullbackCounit E (i ≫ j) M
  exact (isIso_comp_right_iff _ (A.map k)).mp inferInstance

theorem includeSupports_onComplement {B : Scheme} (v : B ⟶ P) [IsOpenImmersion v]
    (rangeEq : Set.range i = j ⁻¹' Set.range v)
    (M : SheafOfModules.{1} (largeCoefficientRing P E)) :
    IsIso ((largeCoefficientPullback E v).map (includeSupports E i j M)) := by
  let e := IsOpenImmersion.isoOfRangeEq i (pullback.fst j v)
    (rangeEq.trans (Scheme.Pullback.range_fst j v).symm)
  let s := e.hom ≫ pullback.snd j v
  have h₁ : e.hom ≫ pullback.fst j v = i := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have h : i ≫ j = s ≫ v := by
    rw [← h₁,Category.assoc,pullback.condition]; exact (Category.assoc _ _ _).symm
  have c : IsPullback i s j v := IsPullback.of_iso_pullback ⟨h⟩ e h₁ rfl
  have c' : IsPullback (𝟙 W) s (i ≫ j) v := IsPullback.of_horiz_isIso_mono ⟨by simpa using h⟩
  let R := largeCoefficientPullback E v
  let A := largeCoefficientOpenExtensionPullbackAdjunction E s
  let G := largeCoefficientPullback E s
  let L := largeCoefficientOpenExtension E s
  let M₁ := (largeCoefficientOpenBoundarySequence E (i ≫ j) M).X₁
  let M₂ := (largeCoefficientOpenBoundarySequence E j M).X₁
  let f := includeSupports E i j M
  haveI : IsIso (A.counit.app (R.obj M₁)) :=
    A.isIso_counit_app_of_iso ((largeCoefficientOpenExtensionBaseChangeIso E (𝟙 W) s (i ≫ j) v c').app _)
  haveI : IsIso (A.counit.app (R.obj M₂)) :=
    A.isIso_counit_app_of_iso ((largeCoefficientOpenExtensionBaseChangeIso E i s j v c).app _)
  let t : R ⋙ G ≅ largeCoefficientPullback E (i ≫ j) :=
    largeCoefficientPullbackCompIso E s v ≪≫ eqToIso (congrArg (largeCoefficientPullback E) h.symm)
  haveI : IsIso ((largeCoefficientPullback E (i ≫ j)).map f) := isoOnOpen E i j M
  haveI : IsIso (G.map (R.map f)) := (NatIso.isIso_map_iff t f).mpr inferInstance
  haveI : IsIso (A.counit.app (R.obj M₁) ≫ R.map f) := (A.counit.naturality (R.map f)) ▸
    inferInstanceAs (IsIso (L.map (G.map (R.map f)) ≫ A.counit.app (R.obj M₂)))
  exact (isIso_comp_left_iff (A.counit.app (R.obj M₁)) _).mp inferInstance

end Katz.FiniteBoundary
