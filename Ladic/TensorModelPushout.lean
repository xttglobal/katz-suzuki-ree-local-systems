/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgConnectedReflection
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The tensor square of algebra maps is a pushout over the outer scalar
ring as well as on underlying rings. -/
theorem commAlg_tensor_isPushout (R S B A : Type u)
    [CommRing R] [CommRing S] [CommRing B] [CommRing A]
    [Algebra R S] [Algebra R B] [Algebra R A] [Algebra S B] [Algebra S A]
    [IsScalarTower R S B] [IsScalarTower R S A] :
    IsPushout (CommAlgCat.ofHom (IsScalarTower.toAlgHom R S B))
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom R S A))
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom R B (B ⊗[S] A)))
      (CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight : A →ₐ[S] B ⊗[S] A).restrictScalars R)) := by
  apply IsPushout.of_map_of_faithful (forget₂ (CommAlgCat R) CommRingCat)
  exact CommRingCat.isPushout_tensorProduct S B A

/-- A tensor model gives a specified pushout square of R-algebras, with
the original map from the limiting base retained. -/
theorem commAlg_tensor_model_isPushout (R S B A T : Type u)
    [CommRing R] [CommRing S] [CommRing B] [CommRing A] [CommRing T]
    [Algebra R S] [Algebra R B] [Algebra R A] [Algebra R T]
    [Algebra S B] [Algebra S A] [Algebra B T]
    [IsScalarTower R S B] [IsScalarTower R S A] [IsScalarTower R B T]
    (e : T ≃ₐ[B] B ⊗[S] A) :
    ∃ k : CommAlgCat.of R A ⟶ CommAlgCat.of R T,
      IsPushout (CommAlgCat.ofHom (IsScalarTower.toAlgHom R S B))
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom R S A))
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom R B T)) k := by
  let eR := CommAlgCat.isoMk (e.symm.restrictScalars R)
  let k := CommAlgCat.ofHom
    ((Algebra.TensorProduct.includeRight : A →ₐ[S] B ⊗[S] A).restrictScalars R) ≫ eR.hom
  refine ⟨k, (commAlg_tensor_isPushout R S B A).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) eR ?_ ?_ ?_ ?_⟩
  · simp
  · simp
  · ext b
    exact e.symm.commutes b
  · simp [k]

end Ladic
