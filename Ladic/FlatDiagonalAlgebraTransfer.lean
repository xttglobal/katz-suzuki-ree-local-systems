/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.RingHom.Flat

@[expose] public section
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A flat diagonal lets flatness over the base transfer to an intermediate
algebra. This is the algebra case of Stacks 092C, using base change of
the multiplication map. -/
theorem flat_algebra_of_flat_diagonal (R S T : Type u)
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (h : (Algebra.TensorProduct.lmul' R (S := S)).Flat)
    [Module.Flat R T] : Module.Flat S T := by
  let q := Algebra.TensorProduct.mapOfCompatibleSMul S R S S T
  let e := Algebra.TensorProduct.lid S T
  have hq : q.Flat := h.mapOfCompatibleSMul S T
  have he : e.toRingHom.Flat := RingHom.Flat.of_bijective e.bijective
  have hi : (algebraMap S (S ⊗[R] T)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have hcomp := hi.comp (hq.comp he)
  have heq : (e.toRingHom.comp q.toRingHom).comp (algebraMap S (S ⊗[R] T)) =
      algebraMap S T := by
    ext s
    simp [e, q, Algebra.TensorProduct.algebraMap_apply, Algebra.smul_def]
  exact RingHom.flat_algebraMap_iff.mp ((congrArg RingHom.Flat heq).mp hcomp)

end Ladic
