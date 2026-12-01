/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeDifferentialPushforwardConstants
public import Ladic.OpenDifferentialConstantsComparison

/-! The canonical differential map along an open immersion is the adjunction
unit followed by the differential restriction isomorphism. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeModuleIso_inv_hom_apply {X : Scheme.{u}} {M N : X.Modules}
    (e : M ≅ N) (U : X.Opens) (x : Γ(M, U)) :
    e.inv.app U (e.hom.app U x) = x := by
  have h := congrArg (fun f : M ⟶ M => f.app U x) e.hom_inv_id
  exact h

theorem nativeOpenPushforward_app {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) (N : X.Modules) (a : (Scheme.Modules.restrictFunctor f).obj M ⟶ N)
    (U : Y.Opens) (x : Γ(M, U)) :
    ((Scheme.Modules.restrictAdjunction f).unit.app M ≫
      (Scheme.Modules.pushforward f).map a).app U x =
        a.app (f ⁻¹ᵁ U) (M.presheaf.map (homOfLE (f.image_preimage_le U)).op x) := rfl

theorem nativeOpenPushforward_derivative {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (M : Y.Modules) (N : X.Modules)
    (a : (Scheme.Modules.restrictFunctor f).obj M ⟶ N)
    (d : ∀ U : Y.Opens, Γ(Y, U) → Γ(M, U))
    (D : ∀ V : X.Opens, Γ(X, V) → Γ(N, V))
    (hn : ∀ U w, M.presheaf.map (homOfLE (f.image_preimage_le U)).op (d U w) =
      d (f ''ᵁ (f ⁻¹ᵁ U)) (Y.presheaf.map (homOfLE (f.image_preimage_le U)).op w))
    (ha : ∀ V v, a.app V (d (f ''ᵁ V) ((f.appIso V).inv v)) = D V v)
    (U : Y.Opens) (w : Γ(Y, U)) :
    ((Scheme.Modules.restrictAdjunction f).unit.app M ≫
      (Scheme.Modules.pushforward f).map a).app U (d U w) = D (f ⁻¹ᵁ U) (f.app U w) := by
  have hs := congrArg (fun g => g w) (f.app_appIso_inv U)
  exact (nativeOpenPushforward_app f M N a U (d U w)).trans
    ((congrArg (a.app (f ⁻¹ᵁ U)) (hn U w)).trans
      ((congrArg (fun z => a.app (f ⁻¹ᵁ U) (d (f ''ᵁ (f ⁻¹ᵁ U)) z)) hs.symm).trans
        (ha (f ⁻¹ᵁ U) (f.app U w))))

theorem nativeModuleDerivation_restrict {X : Scheme.{u}} (M : X.Modules)
    {S : X.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ X.presheaf)
    (d : M.val.Derivation' φ) {U V : X.Opens} (i : V ⟶ U) (a : Γ(X, U)) :
    M.presheaf.map i.op (d.d (X := .op U) a) =
      d.d (X := .op V) (X.presheaf.map i.op a) :=
  (PresheafOfModules.Derivation.d_map d i.op a).symm

theorem nativeOpenPushforward_derivation {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (M : Y.Modules) (N : X.Modules)
    (a : (Scheme.Modules.restrictFunctor f).obj M ⟶ N)
    {S : Y.Opensᵒᵖ ⥤ CommRingCat.{u}} {T : X.Opensᵒᵖ ⥤ CommRingCat.{u}}
    (φ : S ⟶ Y.presheaf) (ψ : T ⟶ X.presheaf)
    (d : M.val.Derivation' φ) (D : N.val.Derivation' ψ)
    (ha : ∀ V v, a.app V (d.d (X := .op (f ''ᵁ V)) ((f.appIso V).inv v)) =
      D.d (X := .op V) v)
    (U : Y.Opens) (w : Γ(Y, U)) :
    ((Scheme.Modules.restrictAdjunction f).unit.app M ≫
      (Scheme.Modules.pushforward f).map a).app U (d.d (X := .op U) w) =
        D.d (X := .op (f ⁻¹ᵁ U)) (f.app U w) := by
  exact nativeOpenPushforward_derivative f M N a
    (fun U => d.d (X := .op U)) (fun V => D.d (X := .op V))
    (fun U w => nativeModuleDerivation_restrict M φ d
      (homOfLE (f.image_preimage_le U)) w) ha U w

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
  (K : Type u) [CommRing K] (k : K →+* Γ(Y, ⊤))
  (k' : K →+* Γ(X, ⊤)) (h : schemeDifferentialPullbackConstants f K k = k')

theorem nativeDifferentialOpenIsoOfConstants_inv_d (U : X.Opens) (a : Γ(X, U)) :
    (nativeDifferentialOpenIsoOfConstants f K k k' h).inv.app U
      ((nativeDifferentialSheafDerivation Y K k).d (X := .op (f ''ᵁ U))
        ((f.appIso U).inv a)) =
      (nativeDifferentialSheafDerivation X K k').d (X := .op U) a := by
  have hd := nativeDifferentialOpenIsoOfConstants_d f K k k' h U a
  have hc := congrArg (fun x =>
    (nativeDifferentialOpenIsoOfConstants f K k k' h).inv.app U x) hd
  exact hc.symm.trans (nativeModuleIso_inv_hom_apply
    (nativeDifferentialOpenIsoOfConstants f K k k' h) U _)

theorem nativeDifferentialPushforwardMapOfConstants_open_d
    (U : Y.Opens) (a : Γ(Y, U)) :
    ((Scheme.Modules.restrictAdjunction f).unit.app (nativeDifferentialModuleSheaf Y K k) ≫
      (Scheme.Modules.pushforward f).map
        (nativeDifferentialOpenIsoOfConstants f K k k' h).inv).app U
      ((nativeDifferentialSheafDerivation Y K k).d (X := .op U) a) =
        (nativeDifferentialSheafDerivation X K k').d (X := .op (f ⁻¹ᵁ U)) (f.app U a) := by
  exact nativeOpenPushforward_derivation f
    (nativeDifferentialModuleSheaf Y K k) (nativeDifferentialModuleSheaf X K k')
    (nativeDifferentialOpenIsoOfConstants f K k k' h).inv
    (schemeConstantPresheafMap Y K k) (schemeConstantPresheafMap X K k')
    (nativeDifferentialSheafDerivation Y K k) (nativeDifferentialSheafDerivation X K k')
    (nativeDifferentialOpenIsoOfConstants_inv_d f K k k' h) U a

theorem nativeDifferentialPushforwardMapOfConstants_open :
    nativeDifferentialPushforwardMapOfConstants f K k k' h =
      (Scheme.Modules.restrictAdjunction f).unit.app
        (nativeDifferentialModuleSheaf Y K k) ≫
          (Scheme.Modules.pushforward f).map
            (nativeDifferentialOpenIsoOfConstants f K k k' h).inv := by
  exact (nativeDifferentialPushforwardMapOfConstants_unique f K k k' h _
    (nativeDifferentialPushforwardMapOfConstants_open_d f K k k' h)).symm

end Ladic
