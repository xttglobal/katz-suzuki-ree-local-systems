/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IntegralSheaf
public import Ladic.PadicCoefficientSystem
public import Ladic.AdditiveFunctorScalarModule

/-! Pointwise multiplication by a coefficient gives endomorphisms of the
additive continuous coefficient sheaf. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u}) (K : Type v) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

def continuousCoefficientScalarEnd (a : K) :
    End ((sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{max u v})).obj
      (coefficientRing X K)) where
  hom := {
    app U := AddCommGrpCat.ofHom (X := C(U.unop.left, K))
      (Y := C(U.unop.left, K)) {
        toFun f := ContinuousMap.const _ a * f
        map_zero' := mul_zero _
        map_add' f g := mul_add _ f g }
    naturality U V f := by
      ext g x
      rfl }

/-- This ring action is pointwise multiplication, not a transported module
structure on a separately defined cohomology group. -/
def continuousCoefficientScalarAction :
    K →+* End ((sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{max u v})).obj
      (coefficientRing X K)) where
  toFun := continuousCoefficientScalarEnd X K
  map_one' := by
    apply Sheaf.hom_ext
    ext U f
    change C(U.unop.left, K) at f
    apply ContinuousMap.ext
    intro x
    exact one_mul _
  map_mul' a b := by
    apply Sheaf.hom_ext
    ext U f
    change C(U.unop.left, K) at f
    apply ContinuousMap.ext
    intro x
    exact mul_assoc a b (f x)
  map_zero' := by
    apply Sheaf.hom_ext
    ext U f
    change C(U.unop.left, K) at f
    apply ContinuousMap.ext
    intro x
    exact zero_mul _
  map_add' a b := by
    apply Sheaf.hom_ext
    ext U f
    change C(U.unop.left, K) at f
    apply ContinuousMap.ext
    intro x
    exact add_mul a b (f x)

variable {K} {L : Type v} [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]

/-- Coefficient reduction intertwines multiplication with the reduced scalar. -/
theorem continuousCoefficientScalarAction_naturality
    (φ : K →+* L) (hφ : Continuous φ) (a : K) :
    continuousCoefficientScalarAction X K a ≫
        (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{max u v})).map
          (coefficientRingHom X φ hφ) =
      (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{max u v})).map
          (coefficientRingHom X φ hφ) ≫ continuousCoefficientScalarAction X L (φ a) := by
  ext U f
  change C(U.unop.left, K) at f
  apply ContinuousMap.ext
  intro x
  exact φ.map_mul a (f x)

end Ladic
