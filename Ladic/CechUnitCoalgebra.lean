/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.CechUnitCoaction
public import Ladic.ScalarExtensionTensorComparison

@[expose] public noncomputable section

universe u

namespace Ladic

open CategoryTheory TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The counit through the explicit tensor comparison is multiplication. -/
theorem cechScalarExtension_counit :
    (nativeComonadTensorIso R S S).hom ≫
      (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).toComonad.ε.app
        (ModuleCat.of S S) =
      ModuleCat.ofHom (Algebra.TensorProduct.lmul'' R).toLinearMap := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s t => rfl

/-- Through the explicit tensor comparisons, comultiplication inserts `1`
in the middle factor of the triple overlap. -/
theorem cechScalarExtension_comultiplication :
    (nativeComonadTensorIso R S S).hom ≫
      (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).toComonad.δ.app
        (ModuleCat.of S S) =
      ModuleCat.ofHom (cechUnit13 R S).toLinearMap ≫
        (nativeComonadTensorIso R S (S ⊗[R] S)).hom ≫
          (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).toComonad.map
            (nativeComonadTensorIso R S S).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s t => rfl

/-- A normalized Čech unit cocycle gives a coalgebra for the
extension/restriction-of-scalars comonad, with carrier the free `S`-line. -/
def cechUnitCoalgebra (g : CechUnitCocycle R S) :
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).toComonad.Coalgebra where
  A := ModuleCat.of S S
  a := ModuleCat.ofHom (cechUnitCoaction R S g.unit) ≫ (nativeComonadTensorIso R S S).hom
  counit := by
    rw [Category.assoc, cechScalarExtension_counit]
    apply ModuleCat.hom_ext
    exact cechUnitCoaction_counit R S g
  coassoc := by
    have h : ModuleCat.ofHom (cechUnitCoaction R S g.unit) ≫
        ModuleCat.ofHom (cechUnit13 R S).toLinearMap =
      ModuleCat.ofHom (cechUnitCoaction R S g.unit) ≫
        ModuleCat.ofHom (AlgebraTensorModule.lTensor S S
          ((cechUnitCoaction R S g.unit).restrictScalars R)) := by
      apply ModuleCat.hom_ext
      exact cechUnitCoaction_coassoc R S g
    rw [Category.assoc, cechScalarExtension_comultiplication]
    rw [← Category.assoc, h]
    simp only [Category.assoc]
    rw [nativeComonadTensorIso_naturality_assoc]
    simp only [Functor.map_comp]

end Ladic
