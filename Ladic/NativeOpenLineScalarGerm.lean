/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeOpenLineStalkLattice

/-! The open-chart stalk basis respects the original module scalar action
on germs, with the scalar in the scheme's local ring. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : CommRingCat.{u}} {Y : Scheme.{u}}
  (f : Spec R ⟶ Y) [IsOpenImmersion f]
  (M : Y.Modules) (N : (Spec R).Modules)
  (e : (Scheme.Modules.restrictFunctor f).obj M ≅ N)
  (c : N ≅ SheafOfModules.unit (Spec R).ringCatSheaf)

theorem openChart_stalkMap_germ_appIso (x : Spec R) (U : (Spec R).Opens)
    (hx : x ∈ U) (r : Γ(Y, f ''ᵁ U)) :
    f.stalkMap x (Y.presheaf.germ (f ''ᵁ U) (f x) (by simpa) r) =
      (Spec R).presheaf.germ U x hx ((f.appIso U).hom r) := by
  rw [f.germ_stalkMap_apply]
  have hr := (Spec R).presheaf.germ_res_apply
    (eqToHom (f.preimage_image_eq U).symm) x hx (f.app (f ''ᵁ U) r)
  have ha := ConcreteCategory.congr_hom (f.appIso_hom U) r
  exact hr.symm.trans (congrArg ((Spec R).presheaf.germ U x hx) ha.symm)

theorem nativeOpenLineStalkCoordinate_germ (x : Spec R) (U : (Spec R).Opens)
    (hx : x ∈ U) (ω : Γ(M, f ''ᵁ U)) :
    (nativeOpenLineStalkCoordinate f M N e c x).hom
      (M.presheaf.germ (f ''ᵁ U) (f x) (by simpa) ω) =
        (asIso (f.stalkMap x)).inv
          ((Spec R).presheaf.germ U x hx (c.hom.app U (e.hom.app U ω))) := by
  change (asIso (f.stalkMap x)).inv
    ((nativeLineStalkCoordinate c x).hom
      ((nativeOpenModuleStalkIso f M N e x).hom
        (M.presheaf.germ (f ''ᵁ U) (f x) (by simpa) ω))) = _
  rw [nativeOpenModuleStalkIso_germ, nativeLineStalkCoordinate_germ]

theorem nativeOpenLineStalkCoordinate_smul_germ (x : Spec R) (U : (Spec R).Opens)
    (hx : x ∈ U) (r : Γ(Y, f ''ᵁ U)) (ω : Γ(M, f ''ᵁ U)) :
    (nativeOpenLineStalkCoordinate f M N e c x).hom
      (M.presheaf.germ (f ''ᵁ U) (f x) (by simpa) (r • ω)) =
      Y.presheaf.germ (f ''ᵁ U) (f x) (by simpa) r *
        (nativeOpenLineStalkCoordinate f M N e c x).hom
          (M.presheaf.germ (f ''ᵁ U) (f x) (by simpa) ω) := by
  let q := (f.appIso U).hom r
  let b := affineLineOpenCoordinate c U (e.hom.app U ω)
  let ρ := (asIso (f.stalkMap x)).inv
  have hact : (((Scheme.Modules.restrictFunctor f).obj M).smul q).hom ω = r • ω := by
    change (f.appIso U).inv ((f.appIso U).hom r) • ω = r • ω
    exact congrArg (fun z => z • ω) (ConcreteCategory.congr_hom (f.appIso U).hom_inv_id r)
  have heq : e.hom.app U ((((Scheme.Modules.restrictFunctor f).obj M).smul q).hom ω) =
      q • e.hom.app U ω :=
    Scheme.Modules.Hom.app_smul e.hom q ω
  have hc_smul (a : Γ(N, U)) :
      affineLineOpenCoordinate c U (q • a) = q * affineLineOpenCoordinate c U a :=
    (c.hom.val.app (.op U)).hom.map_smul q a
  have hc : affineLineOpenCoordinate c U (e.hom.app U (r • ω)) = q * b :=
    (congrArg (fun a => affineLineOpenCoordinate c U (e.hom.app U a)) hact.symm).trans
      ((congrArg (affineLineOpenCoordinate c U) heq).trans (hc_smul (e.hom.app U ω)))
  have hf := openChart_stalkMap_germ_appIso f x U hx r
  have hr : ρ ((Spec R).presheaf.germ U x hx q) =
      Y.presheaf.germ (f ''ᵁ U) (f x) (by simpa) r :=
    (congrArg ρ hf).symm.trans
      (ConcreteCategory.congr_hom (asIso (f.stalkMap x)).hom_inv_id _)
  have hm : ρ ((Spec R).presheaf.germ U x hx (q * b)) =
      ρ ((Spec R).presheaf.germ U x hx q) * ρ ((Spec R).presheaf.germ U x hx b) :=
    (congrArg ρ (((Spec R).presheaf.germ U x hx).hom.map_mul q b)).trans
      (ρ.hom.map_mul _ _)
  exact (nativeOpenLineStalkCoordinate_germ f M N e c x U hx (r • ω)).trans
    ((congrArg (fun z : Γ(Spec R, U) => ρ ((Spec R).presheaf.germ U x hx z)) hc).trans
      (hm.trans ((congrArg (fun z => z * ρ ((Spec R).presheaf.germ U x hx b)) hr).trans
        (congrArg (fun z => Y.presheaf.germ (f ''ᵁ U) (f x) (by simpa) r * z)
          (nativeOpenLineStalkCoordinate_germ f M N e c x U hx ω).symm))))

end Ladic
