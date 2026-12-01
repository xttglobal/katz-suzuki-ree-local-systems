/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineH1PicardClass
public import Ladic.GeometricProetaleModuleMonoidal
public import Ladic.ProetaleH1LineTensor

/-! Pro-etale H1 of the structural multiplicative-group sheaf on Spec R
is the Picard group of R, with addition corresponding to the original
algebraic tensor product. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R]

/-- Tensor compatibility of the descended algebraic modules. -/
def affineH1AlgebraicModuleAddEquiv
    (x y : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1) :
    affineH1AlgebraicModule R (x + y) ≃ₗ[R]
      (affineH1AlgebraicModule R x ⊗[R] affineH1AlgebraicModule R y) :=
  geometricProetaleModuleIsoToLinearEquiv R
    ((affineH1AlgebraicModuleAssociatedIso R (x + y)).symm ≪≫
      proetaleH1AssociatedLineAddIso (Spec (.of R)) x y ≪≫
        moduleTensorIso (R := (largeProetaleStructureRing (Spec (.of R))).obj)
          (affineH1AlgebraicModuleAssociatedIso R x)
          (affineH1AlgebraicModuleAssociatedIso R y) ≪≫
        (geometricProetaleModuleTensorIso R
          (affineH1AlgebraicModule R x) (affineH1AlgebraicModule R y)).symm)

theorem affineH1PicardClass_add
    (x y : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1) :
    affineH1PicardClass R (x + y) = affineH1PicardClass R x * affineH1PicardClass R y :=
  (CommRing.Pic.mk_eq_mk_iff.mpr ⟨affineH1AlgebraicModuleAddEquiv R x y⟩).trans
    CommRing.Pic.mk_tensor

/-- The Picard/cohomology equivalence for every commutative ring, with
mathlib's original Ext-defined cohomology and original Picard group. -/
def affineH1PicardEquiv :
    Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1 ≃+
      Additive (CommRing.Pic R) where
  __ := Equiv.ofBijective (fun x => Additive.ofMul (affineH1PicardClass R x))
    ⟨affineH1PicardClass_injective R, affineH1PicardClass_surjective R⟩
  map_add' := affineH1PicardClass_add R

/-- The equivalence sends a class to the Picard class of its descended
invertible module. -/
theorem affineH1PicardEquiv_apply
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1) :
    affineH1PicardEquiv R x =
      Additive.ofMul (CommRing.Pic.mk R (affineH1AlgebraicModule R x)) := rfl

end Ladic
