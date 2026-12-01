/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOpenModuleStalkIso
import Ladic.NativeLineStalkCoordinate
import Ladic.NativeStalkScalarActionUniqueness

/-! A line frame along any open immersion gives a linear coordinate on
the original colimit module stalk, with its original scalar action and
precise germ formula. The source need not be affine. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}}
  (f : X ⟶ Y) [IsOpenImmersion f]
  (M : Y.Modules) (N : X.Modules)
  (e : (Scheme.Modules.restrictFunctor f).obj M ≅ N)
  (c : N ≅ SheafOfModules.unit X.ringCatSheaf)

def nativeGeneralOpenLineStalkCoordinate (x : X) :
    M.presheaf.stalk (f x) ≅ AddCommGrpCat.of (Y.presheaf.stalk (f x)) :=
  nativeOpenModuleStalkIso f M N e x ≪≫ nativeLineStalkCoordinate c x ≪≫
    (nativeCommRingToAb.mapIso (asIso (f.stalkMap x))).symm

theorem nativeGeneralOpenChart_stalkMap_germ_appIso (x : X) (U : (X).Opens)
    (hx : x ∈ U) (r : Γ(Y, f ''ᵁ U)) :
    f.stalkMap x (Y.presheaf.germ (f ''ᵁ U) (f x) (by simpa) r) =
      (X).presheaf.germ U x hx ((f.appIso U).hom r) := by
  rw [f.germ_stalkMap_apply]
  have hr := (X).presheaf.germ_res_apply
    (eqToHom (f.preimage_image_eq U).symm) x hx (f.app (f ''ᵁ U) r)
  have ha := ConcreteCategory.congr_hom (f.appIso_hom U) r
  exact hr.symm.trans (congrArg ((X).presheaf.germ U x hx) ha.symm)

theorem nativeGeneralOpenLineStalkCoordinate_germ (x : X) (U : (X).Opens)
    (hx : x ∈ U) (ω : Γ(M, f ''ᵁ U)) :
    (nativeGeneralOpenLineStalkCoordinate f M N e c x).hom
      (M.presheaf.germ (f ''ᵁ U) (f x) (by simpa) ω) =
        (asIso (f.stalkMap x)).inv
          ((X).presheaf.germ U x hx (c.hom.app U (e.hom.app U ω))) := by
  change (asIso (f.stalkMap x)).inv
    ((nativeLineStalkCoordinate c x).hom
      ((nativeOpenModuleStalkIso f M N e x).hom
        (M.presheaf.germ (f ''ᵁ U) (f x) (by simpa) ω))) = _
  rw [nativeOpenModuleStalkIso_germ, nativeLineStalkCoordinate_germ]

theorem nativeGeneralOpenLineStalkCoordinate_smul_germ (x : X) (U : (X).Opens)
    (hx : x ∈ U) (r : Γ(Y, f ''ᵁ U)) (ω : Γ(M, f ''ᵁ U)) :
    (nativeGeneralOpenLineStalkCoordinate f M N e c x).hom
      (M.presheaf.germ (f ''ᵁ U) (f x) (by simpa) (r • ω)) =
      Y.presheaf.germ (f ''ᵁ U) (f x) (by simpa) r *
        (nativeGeneralOpenLineStalkCoordinate f M N e c x).hom
          (M.presheaf.germ (f ''ᵁ U) (f x) (by simpa) ω) := by
  let q : Γ(X, U) := (f.appIso U).hom r
  let b : Γ(X, U) := c.hom.app U (e.hom.app U ω)
  let ρ := (asIso (f.stalkMap x)).inv
  have hact : (((Scheme.Modules.restrictFunctor f).obj M).smul q).hom ω = r • ω := by
    change (f.appIso U).inv ((f.appIso U).hom r) • ω = r • ω
    exact congrArg (fun z => z • ω) (ConcreteCategory.congr_hom (f.appIso U).hom_inv_id r)
  have heq : e.hom.app U ((((Scheme.Modules.restrictFunctor f).obj M).smul q).hom ω) =
      q • e.hom.app U ω :=
    Scheme.Modules.Hom.app_smul e.hom q ω
  have hc_smul (a : Γ(N, U)) :
      c.hom.app U (q • a) = q * (show Γ(X, U) from c.hom.app U a) :=
    (c.hom.val.app (.op U)).hom.map_smul q a
  have hc : (show Γ(X, U) from c.hom.app U (e.hom.app U (r • ω))) = q * b :=
    (congrArg (fun a => c.hom.app U (e.hom.app U a)) hact.symm).trans
      ((congrArg (c.hom.app U) heq).trans (hc_smul (e.hom.app U ω)))
  have hf := nativeGeneralOpenChart_stalkMap_germ_appIso f x U hx r
  have hr : ρ ((X).presheaf.germ U x hx q) =
      Y.presheaf.germ (f ''ᵁ U) (f x) (by simpa) r :=
    (congrArg ρ hf).symm.trans
      (ConcreteCategory.congr_hom (asIso (f.stalkMap x)).hom_inv_id _)
  have hm : ρ ((X).presheaf.germ U x hx (q * b)) =
      ρ ((X).presheaf.germ U x hx q) * ρ ((X).presheaf.germ U x hx b) :=
    (congrArg ρ (((X).presheaf.germ U x hx).hom.map_mul q b)).trans
      (ρ.hom.map_mul _ _)
  exact (nativeGeneralOpenLineStalkCoordinate_germ f M N e c x U hx (r • ω)).trans
    ((congrArg (fun z : Γ(X, U) => ρ ((X).presheaf.germ U x hx z)) hc).trans
      (hm.trans ((congrArg (fun z => z * ρ ((X).presheaf.germ U x hx b)) hr).trans
        (congrArg (fun z => Y.presheaf.germ (f ''ᵁ U) (f x) (by simpa) r * z)
          (nativeGeneralOpenLineStalkCoordinate_germ f M N e c x U hx ω).symm))))

def nativeGeneralOpenLineStalkNativeLinearCoordinate (x : X) :
    M.presheaf.stalk (f x) ≃ₗ[Y.presheaf.stalk (f x)] Y.presheaf.stalk (f x) where
  __ := Iso.addCommGroupIsoToAddEquiv (nativeGeneralOpenLineStalkCoordinate f M N e c x)
  map_smul' r ω := by
    obtain ⟨U, hxU, r, rfl⟩ := Y.presheaf.exists_germ_eq r
    obtain ⟨V, hxV, ω, rfl⟩ := M.presheaf.exists_germ_eq ω
    let W := f ⁻¹ᵁ (U ⊓ V)
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    let jr : f ''ᵁ W ⟶ U := homOfLE ((f.image_preimage_le (U ⊓ V)).trans inf_le_left)
    let jm : f ''ᵁ W ⟶ V := homOfLE ((f.image_preimage_le (U ⊓ V)).trans inf_le_right)
    have hr := Y.presheaf.germ_res_apply jr (f x) (by simpa using hxW) r
    have hm := M.presheaf.germ_res_apply jm (f x) (by simpa using hxW) ω
    rw [← hr, ← hm]
    change (nativeGeneralOpenLineStalkCoordinate f M N e c x).hom
      (nativeSchemeStalkSMul M (f x)
        (Y.presheaf.germ (f ''ᵁ W) (f x) (by simpa) (Y.presheaf.map jr.op r))
        (M.presheaf.germ (f ''ᵁ W) (f x) (by simpa) (M.presheaf.map jm.op ω))) = _
    rw [nativeSchemeStalkSMul_germ]
    exact nativeGeneralOpenLineStalkCoordinate_smul_germ f M N e c x W hxW
      (Y.presheaf.map jr.op r) (M.presheaf.map jm.op ω)

end Ladic
