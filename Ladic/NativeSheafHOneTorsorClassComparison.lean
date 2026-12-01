/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeSheafHOneTorsorClass

/-! Equality of the H1 classes supplies an equivariant torsor morphism.
The map uses the proved unique-class fiber torsors and their equivariant
inverses. -/
noncomputable section
namespace Ladic
open CategoryTheory
set_option autoImplicit false
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [EnoughInjectives (Sheaf J Ab.{max u v})]
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]
  (F : Sheaf J Ab.{max u v})

def nativeSheafHOneFiberEqualityHom
    (x y : Sheaf.H.{max u v,max u v} F 1) (h : x = y) :
    AbelianSheafTorsor.Hom (sheafH1FiberTorsor F x) (sheafH1FiberTorsor F y) := by
  subst y
  exact ⟨𝟙 _, fun {_} _ _ => rfl⟩

def nativeSheafHOneTorsorClassEqualityHom
    (P Q : AbelianSheafTorsor F)
    (h : nativeSheafHOneTorsorClass F P = nativeSheafHOneTorsorClass F Q) :
    AbelianSheafTorsor.Hom P Q :=
  ((nativeSheafHOneTorsorClassHom F P).comp
    (nativeSheafHOneFiberEqualityHom F _ _ h)).comp
      (nativeSheafHOneTorsorClassHom F Q).inv

end Ladic
