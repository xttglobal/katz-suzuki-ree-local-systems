/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilDiagonal
import Mathlib.FieldTheory.Separable

/-! Equality of all positive power traces identifies the full
characteristic polynomial of two nonzero semisimple summands. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open Polynomial Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {K V : Type*} [Field K] [IsAlgClosed K] [CharZero K] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V]

theorem scalar_power_semisimple {F : End K V} {d : ℕ} (hd : d ≠ 0)
    {c : K} (hc : c ≠ 0) (e : F^d = c • (1 : End K V)) : F.IsSemisimple := by
  apply End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C c (Nat.cast_ne_zero.mpr hd) hc).squarefree
  rw [map_sub,map_pow,aeval_X,aeval_C,e,Algebra.algebraMap_eq_smul_one,sub_self]

theorem scalar_power_excludes_zero {F : End K V} {d : ℕ} (hd : d ≠ 0)
    {c : K} (hc : c ≠ 0) (e : F^d = c • (1 : End K V)) : 0 ∉ F.charpoly.roots := by
  intro zr
  have root := (Polynomial.mem_roots (LinearMap.charpoly_monic F).ne_zero).mp zr
  obtain ⟨x,hx⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly F 0).mpr root).exists_hasEigenvector
  have eq := hx.pow_apply d
  rw [e,zero_pow hd,zero_smul] at eq
  change c • x = 0 at eq
  exact hx.2 ((smul_eq_zero.mp eq).resolve_left hc)

theorem map_rootPowerSum {L : Type*} [Field L] (j : L →+* K) (S : Multiset L) (r : ℕ) :
    rootPowerSum (S.map j) r = j (rootPowerSum S r) := by
  rw [rootPowerSum,rootPowerSum,map_multiset_sum,Multiset.map_map,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro x _
  exact (map_pow j x r).symm

theorem tracePolynomial_twistedPair (F : End K V) (u : K) (hu : u ≠ 0)
    {d : ℕ} (hd : d ≠ 0) {c : K} (hc : c ≠ 0) (scalar : F^d = c • (1 : End K V))
    (S : Multiset K) (nz : 0 ∉ S)
    (moments : ∀ r : ℕ, rootPowerSum S (r+1) =
      LinearMap.trace K V (F^(r+1)) + u^(r+1) * LinearMap.trace K V (F^(r+1))) :
    ((S.map fun x => X-C x).prod : K[X]) = (F.prodMap (u • F)).charpoly := by
  classical
  let G := u • F
  have ss := scalar_power_semisimple hd hc scalar
  have gss : G.IsSemisimple := End.IsSemisimple_smul u ss
  have scalarG : G^d = (u^d*c) • (1 : End K V) := by
    change (u • F)^d = _
    rw [smul_pow,scalar,smul_smul]
  have gnz := scalar_power_excludes_zero hd (mul_ne_zero (pow_ne_zero _ hu) hc) scalarG
  have eq : S = F.charpoly.roots + G.charpoly.roots := by
    apply rootPowerSum_ext nz
    · simpa only [Multiset.mem_add,not_or] using And.intro (scalar_power_excludes_zero hd hc scalar) gnz
    · intro r
      rw [moments,show rootPowerSum (F.charpoly.roots + G.charpoly.roots) (r+1) =
        rootPowerSum F.charpoly.roots (r+1) + rootPowerSum G.charpoly.roots (r+1) by simp [rootPowerSum],
        ← trace_power_eq_rootPowerSum F ss,← trace_power_eq_rootPowerSum G gss]
      rw [show G^(r+1) = u^(r+1) • F^(r+1) from smul_pow _ _ _,map_smul,smul_eq_mul]
  have roots : (F.prodMap G).charpoly.roots = S := by
    rw [LinearMap.charpoly_prodMap,roots_mul (mul_ne_zero (LinearMap.charpoly_monic F).ne_zero
      (LinearMap.charpoly_monic G).ne_zero),eq]
  rw [← roots]
  exact ((IsAlgClosed.splits (F.prodMap G).charpoly).eq_prod_roots_of_monic
    (LinearMap.charpoly_monic (F.prodMap G))).symm

end Ree.DefiningField.PrymModel
