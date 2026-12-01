/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ArrowKaehlerLength
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Relative differential lengths of scheme stalk maps, their invariance
under open charts, and their affine local-ring formula. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable {X Y U V : Scheme.{u}}

def schemeStalkDifferentialLength (f : X ⟶ Y) (x : X) : ℕ∞ :=
  Module.length (X.presheaf.stalk x) (CommRingCat.KaehlerDifferential (f.stalkMap x))

theorem schemeStalkDifferentialLength_precomp_open (i : U ⟶ X) [IsOpenImmersion i]
    (f : X ⟶ Y) (x : U) :
    schemeStalkDifferentialLength f (i x) = schemeStalkDifferentialLength (i ≫ f) x := by
  haveI : IsIso (i.stalkMap x) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion i›).2 x
  exact arrowKaehler_length_eq (Arrow.isoMk' (f.stalkMap (i x)) ((i ≫ f).stalkMap x)
    (Iso.refl _) (asIso (i.stalkMap x)) (by simp [Scheme.Hom.stalkMap_comp]))

set_option backward.isDefEq.respectTransparency false in
theorem schemeStalkDifferentialLength_postcomp_open (f : U ⟶ V)
    (j : V ⟶ Y) [IsOpenImmersion j] (x : U) :
    schemeStalkDifferentialLength (f ≫ j) x = schemeStalkDifferentialLength f x := by
  haveI : IsIso (j.stalkMap (f x)) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion j›).2 (f x)
  exact arrowKaehler_length_eq (Arrow.isoMk' ((f ≫ j).stalkMap x) (f.stalkMap x)
    (asIso (j.stalkMap (f x))) (Iso.refl _) (by simp [Scheme.Hom.stalkMap_comp]))

theorem schemeStalkDifferentialLength_chart (f : X ⟶ Y) (g : U ⟶ V)
    (i : U ⟶ X) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ f = g ≫ j) (x : U) :
    schemeStalkDifferentialLength f (i x) = schemeStalkDifferentialLength g x := by
  rw [schemeStalkDifferentialLength_precomp_open i f x, h,
    schemeStalkDifferentialLength_postcomp_open g j x]

theorem schemeStalkDifferentialLength_Spec {A B : CommRingCat.{u}}
    (f : A ⟶ B) (p : PrimeSpectrum B) :
    schemeStalkDifferentialLength (Spec.map f) p =
      Module.length (Localization.AtPrime p.asIdeal)
        (CommRingCat.KaehlerDifferential (CommRingCat.ofHom
          (Localization.localRingHom (p.comap f.hom).asIdeal p.asIdeal f.hom rfl))) :=
  arrowKaehler_length_eq (Scheme.arrowStalkMapSpecIso f p)

end Ladic
