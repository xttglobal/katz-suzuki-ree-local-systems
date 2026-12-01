/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenIdealSheafGluing
public import Ladic.IdealSheafStalkOpen
public import Ladic.SchemeStalkKaehlerAnnihilator

/-! Intrinsic differential stalk ideals discharge overlap compatibility
and identify the resulting global quasi-coherent ideal sheaf. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
variable {X Y U V : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem openKaehlerIdealSheaves_compatible (f : X ⟶ Y)
    (i : U ⟶ X) (j : V ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]
    (I : U.IdealSheafData) (J : V.IdealSheafData)
    (hI : ∀ x, idealSheafStalk I x = schemeStalkKaehlerAnnihilator (i ≫ f) x)
    (hJ : ∀ x, idealSheafStalk J x = schemeStalkKaehlerAnnihilator (j ≫ f) x) :
    J.comap (pullback.snd i j) = I.comap (pullback.fst i j) := by
  apply idealSheafData_eq_of_stalks
  intro z
  rw [← idealSheafStalk_comap_open J (pullback.snd i j) z,
    ← idealSheafStalk_comap_open I (pullback.fst i j) z, hJ, hI,
    schemeStalkKaehlerAnnihilator_precomp_open,
    schemeStalkKaehlerAnnihilator_precomp_open]
  rw [← Category.assoc, ← pullback.condition, Category.assoc]

theorem glueOpenKaehlerIdealSheaves_left (f : X ⟶ Y)
    (i : U ⟶ X) (j : V ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]
    [QuasiCompact i] [QuasiCompact j] (I : U.IdealSheafData) (J : V.IdealSheafData)
    (hI : ∀ x, idealSheafStalk I x = schemeStalkKaehlerAnnihilator (i ≫ f) x)
    (hJ : ∀ x, idealSheafStalk J x = schemeStalkKaehlerAnnihilator (j ≫ f) x) :
    (glueOpenIdealSheaves I J i j).comap i = I :=
  glueOpenIdealSheaves_left I J i j (openKaehlerIdealSheaves_compatible f i j I J hI hJ)

theorem glueOpenKaehlerIdealSheaves_right (f : X ⟶ Y)
    (i : U ⟶ X) (j : V ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]
    [QuasiCompact i] [QuasiCompact j] (I : U.IdealSheafData) (J : V.IdealSheafData)
    (hI : ∀ x, idealSheafStalk I x = schemeStalkKaehlerAnnihilator (i ≫ f) x)
    (hJ : ∀ x, idealSheafStalk J x = schemeStalkKaehlerAnnihilator (j ≫ f) x) :
    (glueOpenIdealSheaves I J i j).comap j = J :=
  glueOpenIdealSheaves_right I J i j (openKaehlerIdealSheaves_compatible f j i J I hJ hI)

theorem idealSheafStalk_eq_kaehler_of_chart (f : X ⟶ Y) (i : U ⟶ X)
    [IsOpenImmersion i] (D : X.IdealSheafData) (I : U.IdealSheafData)
    (hD : D.comap i = I)
    (hI : ∀ x, idealSheafStalk I x = schemeStalkKaehlerAnnihilator (i ≫ f) x) (x : U) :
    idealSheafStalk D (i x) = schemeStalkKaehlerAnnihilator f (i x) := by
  haveI : IsIso (i.stalkMap x) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion i›).2 x
  have h := idealSheafStalk_comap_open D i x
  rw [hD, hI, ← schemeStalkKaehlerAnnihilator_precomp_open i f x] at h
  apply_fun Ideal.comap (i.stalkMap x).hom at h
  simpa only [Ideal.comap_map_of_bijective _
    (ConcreteCategory.bijective_of_isIso (i.stalkMap x))] using h

theorem glueOpenKaehlerIdealSheaves_stalk (f : X ⟶ Y)
    (i : U ⟶ X) (j : V ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]
    [QuasiCompact i] [QuasiCompact j] (I : U.IdealSheafData) (J : V.IdealSheafData)
    (hI : ∀ x, idealSheafStalk I x = schemeStalkKaehlerAnnihilator (i ≫ f) x)
    (hJ : ∀ x, idealSheafStalk J x = schemeStalkKaehlerAnnihilator (j ≫ f) x)
    (hcover : ∀ z : X, (∃ x, i x = z) ∨ (∃ x, j x = z)) (z : X) :
    idealSheafStalk (glueOpenIdealSheaves I J i j) z = schemeStalkKaehlerAnnihilator f z := by
  rcases hcover z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact idealSheafStalk_eq_kaehler_of_chart f i _ I
      (glueOpenKaehlerIdealSheaves_left f i j I J hI hJ) hI x
  · exact idealSheafStalk_eq_kaehler_of_chart f j _ J
      (glueOpenKaehlerIdealSheaves_right f i j I J hI hJ) hJ x

end Ladic
