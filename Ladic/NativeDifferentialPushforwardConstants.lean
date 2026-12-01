/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeDifferentialPushforward
public import Ladic.OpenAffineChartConstants
public import Ladic.AffineDifferentialLocalization

/-! Transport of the differential pushforward through a proved constant map
equality. No open immersion is required, including for the affine square. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (K : Type u) [CommRing K] (k : K →+* Γ(Y, ⊤))
  (k' : K →+* Γ(X, ⊤))
  (h : schemeDifferentialPullbackConstants f K k = k')

def nativeDifferentialPushforwardMapOfConstants :
    nativeDifferentialModuleSheaf Y K k ⟶
      (Scheme.Modules.pushforward f).obj (nativeDifferentialModuleSheaf X K k') :=
  nativeDifferentialPushforwardMap f K k ≫
    (Scheme.Modules.pushforward f).map
      (eqToIso (congrArg (nativeDifferentialModuleSheaf X K) h)).hom

theorem nativeDifferentialPushforwardMapOfConstants_d (U : Y.Opens) (a : Γ(Y, U)) :
    (nativeDifferentialPushforwardMapOfConstants f K k k' h).app U
      ((nativeDifferentialSheafDerivation Y K k).d (X := .op U) a) =
        (nativeDifferentialSheafDerivation X K k').d
          (X := .op (f ⁻¹ᵁ U)) (f.app U a) := by
  subst k'
  change (nativeDifferentialPushforwardMap f K k ≫ 𝟙 _).app U
    ((nativeDifferentialSheafDerivation Y K k).d (X := .op U) a) = _
  simpa only [Category.comp_id] using nativeDifferentialPushforwardMap_d f K k U a

theorem nativeDifferentialPushforwardMapOfConstants_unique
    (g : nativeDifferentialModuleSheaf Y K k ⟶
      (Scheme.Modules.pushforward f).obj (nativeDifferentialModuleSheaf X K k'))
    (hg : ∀ (U : Y.Opens) (a : Γ(Y, U)),
      g.app U ((nativeDifferentialSheafDerivation Y K k).d (X := .op U) a) =
        (nativeDifferentialSheafDerivation X K k').d
          (X := .op (f ⁻¹ᵁ U)) (f.app U a)) :
    g = nativeDifferentialPushforwardMapOfConstants f K k k' h := by
  subst k'
  change g = nativeDifferentialPushforwardMap f K k ≫ 𝟙 _
  simpa only [Category.comp_id] using nativeDifferentialPushforwardMap_unique f K k g hg

theorem schemeAffineDifferentialConstants {A B : CommRingCat.{u}} {Z : Scheme.{u}}
    (g : Spec A ⟶ Z) (p : Z ⟶ Spec B) (r : B ⟶ A) (w : g ≫ p = Spec.map r) :
    schemeDifferentialPullbackConstants g B (schemeGlobalConstants p) =
      affineDifferentialConstants r := by
  change ((Scheme.ΓSpecIso B).inv ≫ p.appTop ≫ g.appTop).hom =
    (r ≫ (Scheme.ΓSpecIso A).inv).hom
  rw [← Scheme.Hom.comp_appTop, w, ← Scheme.ΓSpecIso_inv_naturality]

end Ladic
