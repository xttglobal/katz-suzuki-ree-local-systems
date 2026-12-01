/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeUnitStalkCoordinate

/-! A line trivialization identifies its additive stalk with the additive
group of the local ring, with exact germ and scalar laws. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry TopCat Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} {M : X.Modules}
  (e : M ≅ SheafOfModules.unit X.ringCatSheaf)

def nativeLineStalkCoordinate (x : X) :
    M.presheaf.stalk x ≅ AddCommGrpCat.of (X.presheaf.stalk x) :=
  (TopCat.Presheaf.stalkFunctor Ab x).mapIso ((Scheme.Modules.toPresheaf X).mapIso e) ≪≫
    nativeUnitStalkCoordinate X x

theorem nativeLineStalkCoordinate_germ (x : X) (U : X.Opens)
    (hx : x ∈ U) (ω : Γ(M, U)) :
    (nativeLineStalkCoordinate e x).hom (M.presheaf.germ U x hx ω) =
      X.presheaf.germ U x hx (e.hom.app U ω) := by
  change (nativeUnitStalkCoordinate X x).hom
    ((TopCat.Presheaf.stalkFunctor Ab x).map e.hom.mapPresheaf
      (M.presheaf.germ U x hx ω)) = _
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact nativeUnitStalkCoordinate_germ X x U hx (e.hom.app U ω)

theorem nativeLineStalkCoordinate_injective (x : X) :
    Function.Injective (nativeLineStalkCoordinate e x).hom := by
  intro a b h
  have hi (z : M.presheaf.stalk x) :
      (nativeLineStalkCoordinate e x).inv ((nativeLineStalkCoordinate e x).hom z) = z :=
    ConcreteCategory.congr_hom ((nativeLineStalkCoordinate e x).hom_inv_id) z
  exact (hi a).symm.trans ((congrArg (nativeLineStalkCoordinate e x).inv h).trans (hi b))

theorem nativeLineStalkCoordinate_smul_germ (x : X) (U : X.Opens)
    (hx : x ∈ U) (r : Γ(X, U)) (ω : Γ(M, U)) :
    (nativeLineStalkCoordinate e x).hom (M.presheaf.germ U x hx (r • ω)) =
      X.presheaf.germ U x hx r *
        (nativeLineStalkCoordinate e x).hom (M.presheaf.germ U x hx ω) := by
  rw [nativeLineStalkCoordinate_germ, nativeLineStalkCoordinate_germ]
  rw [Scheme.Modules.Hom.app_smul]
  exact (X.presheaf.germ U x hx).hom.map_mul r (e.hom.app U ω)

end Ladic
