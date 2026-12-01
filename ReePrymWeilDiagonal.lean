/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilPowerSums
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Multiset.Fintype

/-! Power traces of a semisimple endomorphism recover its characteristic
roots, with their algebraic multiplicities. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open Polynomial Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
variable {K V : Type*} [Field K] [IsAlgClosed K] [CharZero K] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V]

open Classical in
theorem eigenbasis_of_root_multiset (F : End K V) (ss : F.IsSemisimple) (S : Multiset K)
    (rootsEq : F.charpoly.roots = S) :
    ∃ b : Basis S.ToType K V, ∀ i : S.ToType, F (b i) = (i : K) • b i := by
  classical
  let s : Set V := ⋃ μ : K, (F.eigenspace μ : Set V)
  have sp : ⊤ ≤ Submodule.span K s := by
    dsimp only [s]
    rw [Submodule.span_iUnion]
    simp only [Submodule.span_eq]
    rw [ss.iSup_eigenspace_eq_top]
  let li : LinearIndepOn K id (∅ : Set V) := linearIndepOn_empty K id
  let I := li.extend (Set.empty_subset s)
  let b := Basis.extendLe li (Set.empty_subset s) sp
  have hv (i : I) : ∃ μ : K, F (b i) = μ • b i := by
    have hi : (i.val : V) ∈ s := li.extend_subset (Set.empty_subset s) i.property
    obtain ⟨μ,hμ⟩ := Set.mem_iUnion.mp hi
    exact ⟨μ,by simpa only [b,Basis.extendLe_apply_self] using End.mem_eigenspace_iff.mp hμ⟩
  let μ (i : I) : K := (hv i).choose
  letI : Fintype I := FiniteDimensional.fintypeBasisIndex b
  have diag : LinearMap.toMatrix b b F = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply,(hv j).choose_spec]
    by_cases h : i = j
    · subst i; simp [μ]
    · simp [h,Ne.symm h]
  have roots : F.charpoly.roots = Finset.univ.val.map μ := by
    rw [← LinearMap.charpoly_toMatrix F b,diag,Matrix.charpoly_diagonal]
    change ((Finset.univ.val.map (fun i => X - C (μ i))).prod).roots = _
    simpa only [Multiset.map_map,Function.comp_def] using
      (roots_multiset_prod_X_sub_C (Finset.univ.val.map μ))
  have sEq : S = Finset.univ.val.map μ := rootsEq.symm.trans roots
  subst S
  rw [roots]
  let u := (Finset.univ : Finset I).val
  let enumerate : I ≃ u.ToType := {
    toFun := fun i => u.mkToType i ⟨0,Multiset.count_pos.mpr (Finset.mem_univ i)⟩
    invFun := fun i => (i : I)
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨i,t,ht⟩
      have hle : u.count i ≤ 1 := Multiset.nodup_iff_count_le_one.mp Finset.univ.nodup i
      have ht' : t = 0 := by omega
      subst t
      rfl }
  let e := enumerate.trans (u.mapEquiv μ)
  refine ⟨b.reindex e,?_⟩
  intro w
  obtain ⟨i,rfl⟩ := e.surjective w
  rw [Basis.reindex_apply,e.symm_apply_apply,(hv i).choose_spec]
  exact congrArg (fun t : K => t • b i) ((u.mapEquiv_apply μ (enumerate i)).symm)

private theorem toMatrix_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K V)
    (F : End K V) (μ : ι → K) (h : ∀ i, F (b i) = μ i • b i) :
    LinearMap.toMatrix b b F = Matrix.diagonal μ := by
  ext i j
  rw [LinearMap.toMatrix_apply,h]
  by_cases eq : i = j
  · subst i; simp
  · simp [eq,Ne.symm eq]

theorem trace_power_eq_rootPowerSum (F : End K V) (ss : F.IsSemisimple) (r : ℕ) :
    LinearMap.trace K V (F^r) = rootPowerSum F.charpoly.roots r := by
  classical
  let S := F.charpoly.roots
  obtain ⟨b,h⟩ := eigenbasis_of_root_multiset F ss S rfl
  rw [LinearMap.trace_eq_matrix_trace K b,← LinearMap.toMatrix_pow,toMatrix_eigenbasis b F _ h,
    Matrix.diagonal_pow,Matrix.trace_diagonal]
  change (Finset.univ.val.map (fun i : S.ToType => (i : K)^r)).sum = (S.map (fun a => a^r)).sum
  exact congrArg Multiset.sum (Multiset.map_univ S (fun a : K => a^r))

/-- Two semisimple operators with the same characteristic polynomial
over an algebraically closed field are conjugate. -/
theorem semisimple_conjugacy_of_charpoly {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (F : End K V) (G : End K W) (ss : F.IsSemisimple) (ts : G.IsSemisimple)
    (same : F.charpoly = G.charpoly) : ∃ e : V ≃ₗ[K] W, e.conj F = G := by
  classical
  let S := F.charpoly.roots
  obtain ⟨b,h⟩ := eigenbasis_of_root_multiset F ss S rfl
  obtain ⟨c,k⟩ := eigenbasis_of_root_multiset G ts S (congrArg Polynomial.roots same.symm)
  let e := b.equiv c (Equiv.refl _)
  have eq : e.toLinearMap.comp F = G.comp e.toLinearMap := by
    apply b.ext
    intro i
    simp [e,h,k]
  refine ⟨e,?_⟩
  ext w
  obtain ⟨v,rfl⟩ := e.surjective w
  exact (show e (F (e.symm (e v))) = _ by rw [e.symm_apply_apply]; exact LinearMap.congr_fun eq v)

end Ree.DefiningField.PrymModel
