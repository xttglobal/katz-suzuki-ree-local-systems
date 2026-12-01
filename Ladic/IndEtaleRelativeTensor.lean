/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleEvaluationSection

@[expose] public section
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A relative tensor product of ind-étale R-algebras is ind-étale over
R when their common coefficient algebra is ind-étale. -/
theorem indEtale_relativeTensor (R S B C : Type u)
    [CommRing R] [CommRing S] [CommRing B] [CommRing C]
    [Algebra R S] [Algebra R B] [Algebra R C]
    [Algebra S B] [Algebra S C] [IsScalarTower R S B] [IsScalarTower R S C]
    (hS : IsIndEtale R S) (hB : IsIndEtale R B) (hC : IsIndEtale R C) :
    IsIndEtale R (B ⊗[S] C) := by
  let T := B ⊗[S] C
  let H := etaleNeighborhoodColimit R T
  let ev := (etaleNeighborhoodEvaluation R T).hom
  let l : B →ₐ[R] T := IsScalarTower.toAlgHom R B T
  let r : C →ₐ[R] T :=
    (Algebra.TensorProduct.includeRight : C →ₐ[S] T).restrictScalars R
  obtain ⟨gB, hgB⟩ := (indEtaleNeighborhoodEvaluation_algHom_bijective R T B hB).surjective l
  obtain ⟨gC, hgC⟩ := (indEtaleNeighborhoodEvaluation_algHom_bijective R T C hC).surjective r
  change ev.comp gB = l at hgB
  change ev.comp gC = r at hgC
  have hsc : gB.comp (IsScalarTower.toAlgHom R S B) =
      gC.comp (IsScalarTower.toAlgHom R S C) := by
    apply (indEtaleNeighborhoodEvaluation_algHom_bijective R T S hS).injective
    change ev.comp (gB.comp _) = ev.comp (gC.comp _)
    rw [← AlgHom.comp_assoc, hgB, ← AlgHom.comp_assoc, hgC]
    ext s
    exact (IsScalarTower.algebraMap_apply S B T s).symm.trans
      ((Algebra.TensorProduct.includeRight : C →ₐ[S] T).commutes s).symm
  letI : Algebra S H := (gB.toRingHom.comp (algebraMap S B)).toAlgebra
  let b : B →ₐ[S] H := { gB.toRingHom with commutes' := fun _ => rfl }
  let d : C →ₐ[S] H :=
    { gC.toRingHom with commutes' := fun s => (DFunLike.congr_fun hsc s).symm }
  let k := Algebra.TensorProduct.lift b d (fun _ _ => Commute.all _ _)
  let kR : T →ₐ[R] H :=
    { k.toRingHom with
      commutes' := by
        intro x
        change k ((algebraMap R B x) ⊗ₜ[S] (1 : C)) = algebraMap R H x
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        exact gB.commutes x }
  apply indEtale_of_evaluation_section R T kR
  apply AlgHom.coe_ringHom_injective
  apply Algebra.TensorProduct.ringHom_ext
  · ext x
    change ev (k (x ⊗ₜ[S] (1 : C))) = x ⊗ₜ[S] (1 : C)
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact DFunLike.congr_fun hgB x
  · ext x
    change ev (k ((1 : B) ⊗ₜ[S] x)) = (1 : B) ⊗ₜ[S] x
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact DFunLike.congr_fun hgC x

end Ladic
