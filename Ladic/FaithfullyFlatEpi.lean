/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

@[expose] public section
open TensorProduct
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Module.FaithfullyFlat R S]

/-- Stacks 04VU: a faithfully flat ring epimorphism is an isomorphism.
The epimorphism hypothesis is mathlib's tensor characterization. -/
theorem faithfullyFlat_epi_bijective [Algebra.IsEpi R S] :
    Function.Bijective (algebraMap R S) := by
  refine ⟨FaithfulSMul.algebraMap_injective R S, fun s => ?_⟩
  apply (Algebra.IsEffective.of_faithfullyFlat R S s).mp
  rw [Algebra.TensorProduct.includeLeftSubRight_apply, sub_eq_zero]
  exact ((Algebra.isEpi_iff_forall_one_tmul_eq R S).mp inferInstance s).symm

/-- The algebra equivalence supplied by a faithfully flat epimorphism. -/
noncomputable def faithfullyFlat_epi_equiv [Algebra.IsEpi R S] : R ≃ₐ[R] S :=
  AlgEquiv.ofBijective (Algebra.ofId R S) (faithfullyFlat_epi_bijective R S)

/-- The terminal descent step written directly with the multiplication map. -/
theorem faithfullyFlat_bijective_of_diagonal_injective
    (h : Function.Injective (Algebra.TensorProduct.lmul' R (S := S))) :
    Function.Bijective (algebraMap R S) := by
  haveI : Algebra.IsEpi R S := ⟨h⟩
  exact faithfullyFlat_epi_bijective R S

end Ladic
