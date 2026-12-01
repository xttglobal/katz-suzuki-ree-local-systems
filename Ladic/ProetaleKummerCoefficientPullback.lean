/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KernelCoefficientPullback
public import Ladic.ProetaleGmCohomologyPullback
import Ladic.KummerCohomology

/-! Pullback on the categorical roots-of-unity sheaves. It is induced by
the structural Gm map and the kernel property; no coefficient comparison
or invertibility assumption is used. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Structural Gm pullback commutes with every power endomorphism. -/
theorem proetaleGmInverseImageMap_power (n : ℕ) :
    (proetaleAbInverseImage f).map (largeProetaleMultiplicativePower Y n) ≫
        proetaleGmInverseImageMap f =
      proetaleGmInverseImageMap f ≫ largeProetaleMultiplicativePower X n := by
  simp only [largeProetaleMultiplicativePower_eq_nsmul, Functor.map_nsmul,
    Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.comp_id]
  exact congrArg (fun k : (proetaleAbInverseImage f).obj (largeProetaleMultiplicativeGroup Y) ⟶
      largeProetaleMultiplicativeGroup X => n • k)
    ((congrArg (fun k => k ≫ proetaleGmInverseImageMap f)
      ((proetaleAbInverseImage f).map_id (largeProetaleMultiplicativeGroup Y))).trans
      (Category.id_comp (proetaleGmInverseImageMap f)))

/-- The induced roots-of-unity coefficient map. -/
def proetaleRootsOfUnityInverseImageMap (n : ℕ) :
    (proetaleAbInverseImage f).obj (largeProetaleRootsOfUnity Y n) ⟶
      largeProetaleRootsOfUnity X n :=
  kernelCoefficientPullback (proetaleAbInverseImage f)
    (largeProetaleMultiplicativePower Y n) (largeProetaleMultiplicativePower X n)
    (proetaleGmInverseImageMap f) (proetaleGmInverseImageMap_power f n)

/-- The canonical map preserves the inclusion into structural Gm. -/
@[reassoc]
theorem proetaleRootsOfUnityInverseImageMap_inclusion (n : ℕ) :
    proetaleRootsOfUnityInverseImageMap f n ≫ kernel.ι (largeProetaleMultiplicativePower X n) =
      (proetaleAbInverseImage f).map (kernel.ι (largeProetaleMultiplicativePower Y n)) ≫
        proetaleGmInverseImageMap f :=
  kernelCoefficientPullback_ι (proetaleAbInverseImage f)
    (largeProetaleMultiplicativePower Y n) (largeProetaleMultiplicativePower X n)
    (proetaleGmInverseImageMap f) (proetaleGmInverseImageMap_power f n)

end Ladic
