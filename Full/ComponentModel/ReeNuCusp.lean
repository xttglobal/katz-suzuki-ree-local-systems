/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeNuProperties
import Full.ChartModel.ReeContraction

/-! # `ν₀` sends the point at infinity to the cusp

`gaussianInfinityPoint ≫ ν₀` is the `K`-point `(w, V) = (0, 0)` of the
Artin–Schreier chart at infinity (`cuspPoint`). This is the target of the
reductions of the charts `j ≠ k` in `reduce_comm`: there
`algebraicResidueInclusion j₀ j ≫ reeComponentContraction n k ≫ ν₀` is
`Spec D_j → Spec k₀ → cusp`.
-/
noncomputable section
namespace Ree.ComponentModel.Nu
open Polynomial Ladic Katz.ComponentModel CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false

local instance reeNuCuspFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (K : Type) [Field K] [CharP K 3] (m' : ℕ)

/-- `(w, V) ↦ (0, 0)`. -/
def cuspPoint : asInfinityRing K 3 (m' + 1) (X ^ 2 : K[X]) →+* K :=
  AdjoinRoot.lift (Polynomial.evalRingHom (0 : K)) 0 (by
    rw [asInfinityPolynomial, eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_C,
      eval₂_X, asReflect_sq]
    simp)

theorem eInfS_nuInfinity : (eInfS K).comp (nuInfinity K m') = cuspPoint K m' := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply]
      rw [← AdjoinRoot.algebraMap_eq, nuInfinity_of, eval₂_C, cuspPoint, AdjoinRoot.algebraMap_eq,
        AdjoinRoot.lift_of, IsScalarTower.algebraMap_apply K (Inf K) (InfS K), eInfS_of]
      simp [eInf, AdjoinRoot.algebraMap_eq', AdjoinRoot.lift_of]
    · simp only [RingHom.comp_apply]
      rw [← AdjoinRoot.algebraMap_eq, nuInfinity_of, eval₂_X, cuspPoint, AdjoinRoot.algebraMap_eq,
        AdjoinRoot.lift_of, map_mul, map_pow, eInfS_of, eInf_g]
      simp
  · simp only [RingHom.comp_apply]
    rw [nuInfinity_root, cuspPoint, AdjoinRoot.lift_root, map_mul, map_pow, eInfS_of, eInf_g]
    simp

theorem gaussianInfinityPointRing_eq :
    Ree.LaurentTower.gaussianInfinityPointRing (K := K) =
      (eInfS K).comp (algebraMap (Inf K) (InfS K)) :=
  RingHom.ext fun x => (eInfS_of K x).symm

/-- **`ν₀` sends the point at infinity to the cusp.** -/
theorem gaussianInfinityPoint_nu0 :
    Ree.LaurentTower.gaussianInfinityPoint (K := K) ≫ nu0 K m' =
      Spec.map (CommRingCat.ofHom (cuspPoint K m')) ≫
        asInfinityChart K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m') := by
  have key : Spec.map (CommRingCat.ofHom (eInfS K)) ≫ iotaS K =
      Spec.map (CommRingCat.ofHom (Ree.LaurentTower.gaussianInfinityPointRing (K := K))) := by
    rw [iotaS, ← Spec.map_comp, ← CommRingCat.ofHom_comp, gaussianInfinityPointRing_eq]
  have hp : Ree.LaurentTower.gaussianInfinityPoint (K := K) =
      Spec.map (CommRingCat.ofHom (eInfS K)) ≫ jS K := by
    rw [Ree.LaurentTower.gaussianInfinityPoint, ← key, jS, Category.assoc]
  rw [hp, Category.assoc, jS_nu0, bMap, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, eInfS_nuInfinity]

end Ree.ComponentModel.Nu

#print axioms Ree.ComponentModel.Nu.gaussianInfinityPoint_nu0
