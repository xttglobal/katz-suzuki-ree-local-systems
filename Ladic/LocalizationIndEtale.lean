/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleBaseChange
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {R : Type u} [CommRing R] (M : Submonoid R)

def localizationFiniteDenominator (s : Finset M) : R := ∏ m ∈ s, (m : R)

/-- Principal localizations indexed by finite sets of denominators. -/
noncomputable def localizationAwayDiagram : Finset M ⥤ CommAlgCat.{u} R where
  obj s := CommAlgCat.of R (Localization.Away (localizationFiniteDenominator M s))
  map {s t} f := CommAlgCat.ofHom <|
    IsLocalization.Away.liftAlgHom (localizationFiniteDenominator M s)
      (f := Algebra.ofId R (Localization.Away (localizationFiniteDenominator M t)))
      (IsLocalization.Away.isUnit_of_dvd
        (x := localizationFiniteDenominator M t)
        (Finset.prod_dvd_prod_of_subset s t (fun m : M => (m : R)) (leOfHom f)))
  map_id s := CommAlgCat.hom_ext
    ((IsLocalization.algHom_subsingleton (Submonoid.powers
      (localizationFiniteDenominator M s))).elim _ _)
  map_comp := by
    intro s t v f g
    exact CommAlgCat.hom_ext
      ((IsLocalization.algHom_subsingleton (Submonoid.powers
        (localizationFiniteDenominator M s))).elim _ _)

instance localizationAwayDiagram_isLocalization (s : Finset M) :
    IsLocalization.Away (localizationFiniteDenominator M s)
      ((localizationAwayDiagram M).obj s) :=
  inferInstanceAs (IsLocalization.Away (localizationFiniteDenominator M s)
    (Localization.Away (localizationFiniteDenominator M s)))

/-- The canonical cocone from principal localizations to localization at M. -/
noncomputable def localizationAwayCocone : Cocone (localizationAwayDiagram M) where
  pt := CommAlgCat.of R (Localization M)
  ι :=
    { app := fun s => CommAlgCat.ofHom <|
        IsLocalization.Away.liftAlgHom (localizationFiniteDenominator M s)
          (f := Algebra.ofId R (Localization M))
          (IsLocalization.map_units (Localization M)
            ⟨localizationFiniteDenominator M s, M.prod_mem (fun m _ => m.property)⟩)
      naturality := by
        intro s t f
        exact CommAlgCat.hom_ext
          ((IsLocalization.algHom_subsingleton (Submonoid.powers
            (localizationFiniteDenominator M s))).elim _ _) }

/-- A cocone on all finite-denominator localizations inverts every element of M. -/
theorem localizationAwayCocone_isUnit (c : Cocone (localizationAwayDiagram M)) (m : M) :
    IsUnit (algebraMap R c.pt (m : R)) := by
  have h : IsUnit (algebraMap R ((localizationAwayDiagram M).obj {m}) (m : R)) := by
    simpa only [localizationFiniteDenominator, Finset.prod_singleton] using
      (IsLocalization.Away.algebraMap_isUnit (localizationFiniteDenominator M {m})
        (S := (localizationAwayDiagram M).obj {m}))
  let f : (localizationAwayDiagram M).obj {m} →ₐ[R] c.pt := (c.ι.app {m}).hom
  exact (congrArg IsUnit (f.commutes (m : R))).mp (h.map f.toRingHom)

/-- Localization at M is the filtered colimit of its principal localizations. -/
noncomputable def localizationAwayIsColimit : IsColimit (localizationAwayCocone M) where
  desc c := CommAlgCat.ofHom <| IsLocalization.liftAlgHom
    (S := Localization M) (f := Algebra.ofId R c.pt) (localizationAwayCocone_isUnit M c)
  fac _ s := CommAlgCat.hom_ext
    ((IsLocalization.algHom_subsingleton (Submonoid.powers
      (localizationFiniteDenominator M s))).elim _ _)
  uniq _ _ _ := CommAlgCat.hom_ext
    ((IsLocalization.algHom_subsingleton M (S := Localization M)).elim _ _)

/-- Arbitrary localizations are ind-étale by their finite-denominator presentation. -/
theorem localization_isIndEtale : IsIndEtale R (Localization M) := by
  refine ⟨Finset M, inferInstance, inferInstance, localizationAwayDiagram M, ?_, ?_⟩
  · intro s
    exact Algebra.Etale.of_isLocalizationAway (localizationFiniteDenominator M s)
  · exact ⟨(colimit.isColimit (localizationAwayDiagram M)).coconePointUniqueUpToIso
      (localizationAwayIsColimit M)⟩

theorem isLocalization_isIndEtale (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization M S] : IsIndEtale R S :=
  indEtale_of_algEquiv R (IsLocalization.algEquiv M (Localization M) S)
    (localization_isIndEtale M)

end Ladic
