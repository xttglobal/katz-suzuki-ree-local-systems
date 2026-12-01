/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeGeometricPicardPullback
public import Ladic.NativeGeometricPicard

/-! The geometric pullback is an additive homomorphism for the geometric
Picard group structure. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)

def nativeGeometricPicardPullbackHom :
    NativeGeometricPicard Y →+ NativeGeometricPicard X where
  toFun := nativeGeometricPicardPullback f
  map_zero' := nativeGeometricPicardPullback_zero f
  map_add' := nativeGeometricPicardPullback_add f

@[simp] theorem nativeGeometricPicardPullbackHom_apply (a : NativeGeometricPicard Y) :
    nativeGeometricPicardPullbackHom f a = nativeGeometricPicardPullback f a := rfl

theorem nativeGeometricPicardPullbackHom_comp (g : Y ⟶ Z) :
    nativeGeometricPicardPullbackHom (f ≫ g) =
      (nativeGeometricPicardPullbackHom f).comp (nativeGeometricPicardPullbackHom g) := by
  ext a
  exact nativeGeometricPicardPullback_comp f g a

@[simp] theorem nativeGeometricPicardPullbackHom_id :
    nativeGeometricPicardPullbackHom (𝟙 X) = AddMonoidHom.id (NativeGeometricPicard X) := by
  ext a
  exact nativeGeometricPicardPullback_id a

/-- A scheme isomorphism induces the geometric Picard pullback equivalence,
with inverse given by inverse-image along its inverse. -/
def nativeGeometricPicardPullbackEquiv (e : X ≅ Y) :
    NativeGeometricPicard Y ≃+ NativeGeometricPicard X where
  toFun := nativeGeometricPicardPullback e.hom
  invFun := nativeGeometricPicardPullback e.inv
  left_inv a := by
    rw [← nativeGeometricPicardPullback_comp, e.inv_hom_id]
    exact nativeGeometricPicardPullback_id a
  right_inv a := by
    rw [← nativeGeometricPicardPullback_comp, e.hom_inv_id]
    exact nativeGeometricPicardPullback_id a
  map_add' := nativeGeometricPicardPullback_add e.hom

end Ladic
