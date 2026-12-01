/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FaithfullyFlatTowerDescent
public import Mathlib.RingTheory.Etale.Weakly

@[expose] public section
namespace Ladic
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Module.FaithfullyFlat S T]

/-- Flatness of the diagonal descends through a faithfully flat extension.
Stacks, Tag 092K(1). -/
theorem flat_diagonal_of_faithfullyFlat
    (hT : (Algebra.TensorProduct.lmul' R (S := T)).Flat) :
    (Algebra.TensorProduct.lmul' R (S := S)).Flat := by
  let mS := (Algebra.TensorProduct.lmul' R (S := S)).toRingHom
  let mT := (Algebra.TensorProduct.lmul' R (S := T)).toRingHom
  let g := Algebra.TensorProduct.map (IsScalarTower.toAlgHom R S T)
    (IsScalarTower.toAlgHom R S T)
  have hflat : (algebraMap S T).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have hg : g.Flat := hflat.tensorProductMap hflat
  have hsq : mT.comp g.toRingHom = (algebraMap S T).comp mS := by
    ext <;> simp [mS, mT, g]
  have hcomp : ((algebraMap S T).comp mS).Flat :=
    (congrArg RingHom.Flat hsq).mp (hg.comp hT)
  letI : Algebra (S ⊗[R] S) S := mS.toAlgebra
  letI : Algebra (S ⊗[R] S) T := ((algebraMap S T).comp mS).toAlgebra
  haveI : IsScalarTower (S ⊗[R] S) S T := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Module.Flat (S ⊗[R] S) T := hcomp
  exact flat_of_faithfullyFlat_tower (S ⊗[R] S) S T

/-- Weak étaleness descends through a faithfully flat extension.
Stacks, Tag 092K(2). -/
theorem weaklyEtale_of_faithfullyFlat [Algebra.WeaklyEtale R T] :
    Algebra.WeaklyEtale R S where
  flat := flat_of_faithfullyFlat_tower R S T
  flat_lmul' := flat_diagonal_of_faithfullyFlat R S T
    (Algebra.WeaklyEtale.flat_lmul' R T)

end Ladic
