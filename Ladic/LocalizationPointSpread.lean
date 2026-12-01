/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LocalizationIndEtale
public import Ladic.CommAlgFinitePresentable

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A point of a finitely presented algebra in a localization spreads to a
principal localization, with its map to the original localization. -/
theorem finitePresentation_localization_point_spread (R A : Type u)
    [CommRing R] [CommRing A] [Algebra R A] [Algebra.FinitePresentation R A]
    (M : Submonoid R) (f : A →ₐ[R] Localization M) :
    ∃ (s : R) (hs : s ∈ M) (g : A →ₐ[R] Localization.Away s),
      (IsLocalization.Away.liftAlgHom s
        (f := Algebra.ofId R (Localization M)) (IsLocalization.map_units _ ⟨s, hs⟩)).comp g = f := by
  obtain ⟨j, g, hg⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (localizationAwayIsColimit M) (CommAlgCat.ofHom f)
  refine ⟨localizationFiniteDenominator M j, M.prod_mem (fun m _ => m.property), g.hom, ?_⟩
  exact congrArg CommAlgCat.Hom.hom hg

end Ladic
