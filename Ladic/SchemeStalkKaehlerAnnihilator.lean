/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ArrowKaehlerAnnihilator
public import Ladic.SchemeStalkDifferentialLength

/-! Intrinsic relative differential annihilator ideals in scheme stalks. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable {X Y U V : Scheme.{u}}

def schemeStalkKaehlerAnnihilator (f : X ⟶ Y) (x : X) : Ideal (X.presheaf.stalk x) :=
  arrowKaehlerAnnihilator (f.stalkMap x)

theorem schemeStalkKaehlerAnnihilator_precomp_open
    (i : U ⟶ X) [IsOpenImmersion i] (f : X ⟶ Y) (x : U) :
    (schemeStalkKaehlerAnnihilator f (i x)).map (i.stalkMap x).hom =
      schemeStalkKaehlerAnnihilator (i ≫ f) x := by
  haveI : IsIso (i.stalkMap x) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion i›).2 x
  exact arrowKaehlerAnnihilator_map (Arrow.isoMk' (f.stalkMap (i x)) ((i ≫ f).stalkMap x)
    (Iso.refl _) (asIso (i.stalkMap x)) (by simp [Scheme.Hom.stalkMap_comp]))

set_option backward.isDefEq.respectTransparency false in
theorem schemeStalkKaehlerAnnihilator_postcomp_open
    (f : U ⟶ V) (j : V ⟶ Y) [IsOpenImmersion j] (x : U) :
    schemeStalkKaehlerAnnihilator (f ≫ j) x = schemeStalkKaehlerAnnihilator f x := by
  haveI : IsIso (j.stalkMap (f x)) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion j›).2 (f x)
  have h := arrowKaehlerAnnihilator_map
    (Arrow.isoMk' ((f ≫ j).stalkMap x) (f.stalkMap x)
      (asIso (j.stalkMap (f x))) (Iso.refl _) (by simp [Scheme.Hom.stalkMap_comp]))
  change (schemeStalkKaehlerAnnihilator (f ≫ j) x).map
    (RingHom.id (U.presheaf.stalk x)) = schemeStalkKaehlerAnnihilator f x at h
  simpa only [Ideal.map_id] using h

theorem schemeStalkKaehlerAnnihilator_chart (f : X ⟶ Y) (g : U ⟶ V)
    (i : U ⟶ X) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ f = g ≫ j) (x : U) :
    (schemeStalkKaehlerAnnihilator f (i x)).map (i.stalkMap x).hom =
      schemeStalkKaehlerAnnihilator g x := by
  rw [schemeStalkKaehlerAnnihilator_precomp_open i f x, h,
    schemeStalkKaehlerAnnihilator_postcomp_open g j x]

theorem schemeStalkKaehlerAnnihilator_Spec {A B : CommRingCat.{u}}
    (f : A ⟶ B) (p : PrimeSpectrum B) :
    (schemeStalkKaehlerAnnihilator (Spec.map f) p).map (Spec.stalkIso B p).hom.hom =
      arrowKaehlerAnnihilator (CommRingCat.ofHom
        (Localization.localRingHom (p.comap f.hom).asIdeal p.asIdeal f.hom rfl)) :=
  arrowKaehlerAnnihilator_map (Scheme.arrowStalkMapSpecIso f p)

end Ladic
