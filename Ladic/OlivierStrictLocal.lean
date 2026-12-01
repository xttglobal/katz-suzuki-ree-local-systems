/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.StrictLocalGeometricFiber
public import Ladic.WeaklyEtaleDiagonalCriterion
public import Mathlib.FieldTheory.IsSepClosed

@[expose] public section
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (A B : Type u) [CommRing A] [CommRing B]
  [StrictHenselianLocalRing A] [IsLocalRing B]
  [Algebra A B] [Algebra.WeaklyEtale A B] [IsLocalHom (algebraMap A B)]

/-- The geometric-fiber isomorphism makes maps to a separably closed
field unique, with no finiteness hypothesis on B. -/
theorem strictLocal_sepClosed_algHom_unique (K : Type u) [Field K]
    [IsSepClosed K] [Algebra A K] (f g : B →ₐ[A] K) : f = g := by
  apply (AlgHom.liftEquiv A K B K).injective
  apply AlgHom.ext
  intro x
  obtain ⟨k, rfl⟩ := (strictLocal_sepClosed_fieldTensor_bijective A B K).surjective x
  rw [AlgHom.commutes, AlgHom.commutes]

/-- The multiplication diagonal has dense image on spectra. At every
prime of B tensor B, embed its fraction residue field in a separable
closure and use uniqueness of the two maps from B. -/
theorem strictLocal_weaklyEtale_dense_diagonal :
    DenseRange (PrimeSpectrum.comap (Algebra.TensorProduct.lmul' A (S := B)).toRingHom) := by
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  intro x hx
  apply nilpotent_iff_mem_prime.mpr
  intro P hP
  haveI := hP
  let D := B ⊗[A] B
  let Q := D ⧸ P
  let F := FractionRing Q
  let K := SeparableClosure F
  let q : D →+* K := (algebraMap F K).comp
    ((algebraMap Q F).comp (Ideal.Quotient.mk P))
  letI : Algebra D K := q.toAlgebra
  letI : Algebra A K := (q.comp (algebraMap A D)).toAlgebra
  haveI : IsScalarTower A D K := .of_algebraMap_eq fun _ ↦ rfl
  let qA : D →ₐ[A] K := IsScalarTower.toAlgHom A D K
  let f : B →ₐ[A] K := qA.comp Algebra.TensorProduct.includeLeft
  let g : B →ₐ[A] K := qA.comp Algebra.TensorProduct.includeRight
  have hfg : f = g := strictLocal_sepClosed_algHom_unique A B K f g
  have hfac : qA = f.comp (Algebra.TensorProduct.lmul' A (S := B)) := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro b
      change f b = f ((Algebra.TensorProduct.lmul' A (S := B)) (b ⊗ₜ[A] 1))
      simp
    · apply AlgHom.ext
      intro b
      change g b = f ((Algebra.TensorProduct.lmul' A (S := B)) (1 ⊗ₜ[A] b))
      simpa using (AlgHom.congr_fun hfg b).symm
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsFractionRing.injective Q F
  apply (algebraMap F K).injective
  change qA x = qA 0
  rw [map_zero, hfac]
  change f ((Algebra.TensorProduct.lmul' A (S := B)) x) = 0
  rw [show (Algebra.TensorProduct.lmul' A (S := B)) x = 0 from hx, map_zero]

/-- Olivier's theorem (Stacks 092Z): a local weakly étale map from a
strictly henselian local ring is an isomorphism. -/
theorem strictLocal_weaklyEtale_bijective : Function.Bijective (algebraMap A B) :=
  local_weaklyEtale_bijective_of_dense_diagonal A B
    (strictLocal_weaklyEtale_dense_diagonal A B)

/-- The algebra equivalence in Olivier's theorem. -/
noncomputable def strictLocal_weaklyEtale_equiv : A ≃ₐ[A] B :=
  AlgEquiv.ofBijective (Algebra.ofId A B) (strictLocal_weaklyEtale_bijective A B)

end Ladic
