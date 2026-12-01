/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeneralOpenLineStalkCoordinate
import Ladic.NativeOverRestrictionFrameCoefficient
import Ladic.NativeLineUnitPowerZeroIdeal

/-! The intrinsic zero ideal of the same global line section is computed
from its over-frame coefficient. The coordinate uses the original
colimit module action on the stalk. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)

def nativeOverFrameStalkLinearCoordinate
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) (x : U) :
    M.presheaf.stalk x.1 ≃ₗ[X.presheaf.stalk x.1] X.presheaf.stalk x.1 :=
  nativeGeneralOpenLineStalkNativeLinearCoordinate U.ι M
    (SheafOfModules.unit U.toScheme.ringCatSheaf)
    (nativeOverRestrictionFrameIso M U e) (Iso.refl _) x

theorem nativeOpenTopRingGerm (x : U) (c : Γ(X, U)) :
    (asIso (U.ι.stalkMap x)).inv
      (U.toScheme.presheaf.germ ⊤ x trivial (U.topIso.inv c)) =
    X.presheaf.germ U x.1 x.2 c := by
  have hi : asIso (U.ι.stalkMap x) = (U.stalkIso x).symm :=
    Iso.ext (U.stalkIso_inv x).symm
  rw [hi]
  have hg := ConcreteCategory.congr_hom (U.germ_stalkIso_hom x (V := ⊤) trivial)
    (U.topIso.inv c)
  exact hg.trans (X.presheaf.germ_res_apply (eqToHom U.ι_image_top) x.1
    (by exact ⟨x, trivial, rfl⟩) c)

theorem nativeOverFrameStalkLinearCoordinate_globalSection
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (s : Γ(M, ⊤)) (x : U) :
    nativeOverFrameStalkLinearCoordinate M U e x (M.presheaf.germ ⊤ x.1 trivial s) =
      X.presheaf.germ U x.1 x.2 (nativeOverUnitEndomorphismCoefficient U
        ((nativeGlobalSectionUnitMap M s).over U ≫ e.hom)) := by
  let e' := nativeOverRestrictionFrameIso M U e
  let ω := M.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op s
  have hs := M.presheaf.germ_res_apply
    (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)) x.1 (by exact ⟨x, trivial, rfl⟩) s
  have hg := nativeGeneralOpenLineStalkCoordinate_germ U.ι M
    (SheafOfModules.unit U.toScheme.ringCatSheaf) e' (Iso.refl _) x ⊤ trivial ω
  have hc := nativeOverRestrictionFrameIso_globalCoefficient M U e s
  exact (congrArg (nativeOverFrameStalkLinearCoordinate M U e x) hs).symm.trans
    (hg.trans ((congrArg (fun z : Γ(U.toScheme, ⊤) =>
      (asIso (U.ι.stalkMap x)).inv (U.toScheme.presheaf.germ ⊤ x trivial z)) hc).trans
        (nativeOpenTopRingGerm U x _)))

theorem nativeOverFrame_globalSection_zeroIdeal
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (s : Γ(M, ⊤)) (x : U) :
    nativeGlobalLineSectionZeroIdeal M s x.1 =
      Ideal.span {X.presheaf.germ U x.1 x.2
        (nativeOverUnitEndomorphismCoefficient U
          ((nativeGlobalSectionUnitMap M s).over U ≫ e.hom))} := by
  exact (lineSectionQuotient_annihilator (nativeOverFrameStalkLinearCoordinate M U e x)
    (M.presheaf.germ ⊤ x.1 trivial s)).trans
      (congrArg (fun z => Ideal.span {z})
        (nativeOverFrameStalkLinearCoordinate_globalSection M U e s x))

end Ladic
