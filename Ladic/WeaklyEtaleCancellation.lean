/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleRingHom

@[expose] public section
open CategoryTheory AlgebraicGeometry
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Reconcile the induced algebra of a ring map with the specified algebra. -/
theorem ringHomWeaklyEtale_algebraMap_iff (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] :
    RingHomWeaklyEtale (algebraMap R S) ↔ Algebra.WeaklyEtale R S := by
  rw [RingHomWeaklyEtale, toAlgebra_algebraMap]

/-- Cancellation of a weakly étale base map, transported from the
flat-diagonal criterion on affine schemes (Stacks 0951). -/
theorem weaklyEtale_of_restrictScalars (R S T : Type u)
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.WeaklyEtale R S] [Algebra.WeaklyEtale R T] :
    Algebra.WeaklyEtale S T := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap S T))
  let g := Spec.map (CommRingCat.ofHom (algebraMap R S))
  haveI : WeaklyEtale g := (weaklyEtale_spec_iff _).mpr
    ((ringHomWeaklyEtale_algebraMap_iff R S).mpr inferInstance)
  haveI : WeaklyEtale (f ≫ g) := by
    have he : f ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
      rw [← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R S T).symm
    rw [he]
    exact (weaklyEtale_spec_iff _).mpr
      ((ringHomWeaklyEtale_algebraMap_iff R T).mpr inferInstance)
  haveI : WeaklyEtale f := WeaklyEtale.of_comp f g
  exact (ringHomWeaklyEtale_algebraMap_iff S T).mp
    ((weaklyEtale_spec_iff (CommRingCat.ofHom (algebraMap S T))).mp
      (inferInstanceAs (WeaklyEtale f)))

end Ladic
