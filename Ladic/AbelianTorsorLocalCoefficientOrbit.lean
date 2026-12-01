/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AbelianTorsorDifference
import Ladic.AbelianTorsorCoefficientHom

/-! Local coefficient-equivariant maps are determined by chosen torsor
sections. Changing these local sections retains the map exactly when the
source and target transitions agree under the original coefficient
morphism. -/
noncomputable section
namespace Ladic
open CategoryTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F G : Sheaf J Ab.{w}} (φ : F ⟶ G)
  (P : AbelianSheafTorsor F) (Q : AbelianSheafTorsor G)

def torsorCoefficientOrbit {U : Cᵒᵖ}
    (p : P.carrier.obj.obj U) (q : Q.carrier.obj.obj U)
    (x : P.carrier.obj.obj U) : Q.carrier.obj.obj U :=
  Q.act (φ.hom.app U (P.difference p x)) q

theorem torsorCoefficientOrbit_changeOrigin {U : Cᵒᵖ}
    (p' p : P.carrier.obj.obj U) (q' q : Q.carrier.obj.obj U)
    (h : φ.hom.app U (P.difference p' p) = Q.difference q' q)
    (x : P.carrier.obj.obj U) :
    torsorCoefficientOrbit φ P Q p' q' x = torsorCoefficientOrbit φ P Q p q x := by
  change Q.act (φ.hom.app U (P.difference p' x)) q' =
    Q.act (φ.hom.app U (P.difference p x)) q
  rw [P.difference_trans p' p x, map_add, add_comm, Q.add_act, h, Q.difference_act]

theorem torsorCoefficientOrbit_action {U : Cᵒᵖ}
    (p : P.carrier.obj.obj U) (q : Q.carrier.obj.obj U)
    (a : F.obj.obj U) (x : P.carrier.obj.obj U) :
    torsorCoefficientOrbit φ P Q p q (P.act a x) =
      Q.act (φ.hom.app U a) (torsorCoefficientOrbit φ P Q p q x) := by
  have h : P.difference x (P.act a x) = a := P.difference_eq x (P.act a x) a rfl
  change Q.act (φ.hom.app U (P.difference p (P.act a x))) q = _
  rw [P.difference_trans p x (P.act a x), h, map_add, add_comm, Q.add_act]
  rfl

theorem torsorCoefficientOrbit_restrict {U V : Cᵒᵖ} (f : U ⟶ V)
    (p : P.carrier.obj.obj U) (q : Q.carrier.obj.obj U)
    (x : P.carrier.obj.obj U) :
    Q.carrier.obj.map f (torsorCoefficientOrbit φ P Q p q x) =
      torsorCoefficientOrbit φ P Q (P.carrier.obj.map f p)
        (Q.carrier.obj.map f q) (P.carrier.obj.map f x) := by
  change Q.carrier.obj.map f (Q.act (φ.hom.app U (P.difference p x)) q) = _
  rw [Q.act_naturality]
  have h : G.obj.map f (φ.hom.app U (P.difference p x)) =
      φ.hom.app V (F.obj.map f (P.difference p x)) :=
    (ConcreteCategory.congr_hom (φ.hom.naturality f) _).symm
  rw [h, P.difference_naturality]
  rfl

end Ladic
