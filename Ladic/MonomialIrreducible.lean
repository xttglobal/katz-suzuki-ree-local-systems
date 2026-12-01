/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EndDimIrreducible
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public noncomputable section

/-! # Irreducibility from separating diagonal operators and transitive coordinates

This is the elementary monomial-representation argument behind the Ree
wild-module construction. Separating diagonal operators force every commuting
endomorphism to be diagonal; transitivity forces its diagonal entries equal.
Maschke then gives irreducibility. No classification of finite groups is used.
-/

namespace Ladic

open Representation Module
open scoped Classical

variable {K G ι H : Type} [Field K] [Group G] [Fintype ι]
  (ρ : Representation K G (ι → K)) (diag : H → G) (weight : H → ι → K)
  (hdiag : ∀ h f i, ρ (diag h) f i = weight h i * f i)
  (hsep : ∀ i j, i ≠ j → ∃ h, weight h i ≠ weight h j)
  (htrans : ∀ i j, ∃ g c, c ≠ 0 ∧ ∀ f, ρ g f i = c * f j)

include hdiag hsep in
omit [Fintype ι] in
/-- An intertwiner has no off-diagonal entries. -/
theorem monomial_intertwiner_offDiagonal
    (T : IntertwiningMap ρ ρ) {i j : ι} (hij : i ≠ j) :
    T (Pi.single j 1) i = 0 := by
  classical
  obtain ⟨h, hh⟩ := hsep i j hij
  have hs : ρ (diag h) (Pi.single j 1) = weight h j • Pi.single j 1 := by
    funext x
    rw [hdiag]
    by_cases hx : x = j <;> simp [hx]
  have hc := congrFun (IntertwiningMap.isIntertwining ρ ρ T (diag h) (Pi.single j 1)) i
  rw [hs, map_smul, hdiag] at hc
  change weight h j * T (Pi.single j 1) i = weight h i * T (Pi.single j 1) i at hc
  exact (mul_eq_mul_right_iff.mp hc).resolve_left (Ne.symm hh)

include hdiag hsep in
/-- An intertwiner acts by its diagonal entries on every function. -/
theorem monomial_intertwiner_apply
    (T : IntertwiningMap ρ ρ) (f : ι → K) (i : ι) :
    T f i = T (Pi.single i 1) i * f i := by
  classical
  have hs : f = ∑ j, f j • Pi.single j 1 := by
    funext j
    simp [Pi.single_apply]
  calc
    T f i = T (∑ j, f j • Pi.single j 1) i := congrArg (fun f => T f i) hs
    _ = ∑ j, f j * T (Pi.single j 1) i := by simp
    _ = f i * T (Pi.single i 1) i := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        rw [monomial_intertwiner_offDiagonal ρ diag weight hdiag hsep T (Ne.symm hji), mul_zero]
      · simp
    _ = T (Pi.single i 1) i * f i := mul_comm _ _

include hdiag hsep htrans in
/-- All diagonal entries of an intertwiner agree. -/
theorem monomial_intertwiner_diagonal_eq
    (T : IntertwiningMap ρ ρ) (i j : ι) :
    T (Pi.single i 1) i = T (Pi.single j 1) j := by
  classical
  obtain ⟨g, c, hc, hg⟩ := htrans i j
  have h := congrFun (IntertwiningMap.isIntertwining ρ ρ T g (Pi.single j 1)) i
  rw [monomial_intertwiner_apply ρ diag weight hdiag hsep, hg, hg,
    monomial_intertwiner_apply ρ diag weight hdiag hsep] at h
  simp only [Pi.single_eq_same, mul_one] at h
  exact (mul_left_cancel₀ hc) (by simpa [mul_comm] using h)

variable [Nonempty ι]

include hdiag hsep htrans in
/-- Every equivariant endomorphism is scalar. -/
theorem monomial_intertwiner_scalar (T : IntertwiningMap ρ ρ) :
    ∃ c : K, c • IntertwiningMap.id ρ = T := by
  classical
  let i : ι := Classical.choice inferInstance
  refine ⟨T (Pi.single i 1) i, ?_⟩
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  funext j
  change T (Pi.single i 1) i * f j = T f j
  calc
    _ = T (Pi.single j 1) j * f j := congrArg (fun c => c * f j)
      (monomial_intertwiner_diagonal_eq ρ diag weight hdiag hsep htrans T i j)
    _ = T f j := (monomial_intertwiner_apply ρ diag weight hdiag hsep T f j).symm

include hdiag hsep htrans in
/-- The equivariant endomorphism space has dimension one. -/
theorem monomial_intertwiner_finrank :
    finrank K (IntertwiningMap ρ ρ) = 1 := by
  classical
  apply finrank_eq_one (IntertwiningMap.id ρ)
  · intro hz
    let i : ι := Classical.choice inferInstance
    have hh := congrArg (fun T : IntertwiningMap ρ ρ => T (fun _ => 1) i) hz
    exact one_ne_zero hh
  · exact monomial_intertwiner_scalar ρ diag weight hdiag hsep htrans

include hdiag hsep htrans in
/-- Maschke and the scalar commutant prove irreducibility. -/
theorem monomial_isIrreducible [Finite G] [CharZero K] : ρ.IsIrreducible := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Invertible (Nat.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos).ne')
  apply Ladic.isIrreducible_of_endDim_eq_one ρ
  rw [(Representation.invariantsEquivIntertwiningMap ρ ρ).finrank_eq]
  exact monomial_intertwiner_finrank ρ diag weight hdiag hsep htrans

end Ladic
