/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuadraticHecke

@[expose] public noncomputable section

/-! # Canonical Bruhat coefficients for the square of the Weyl-sum operator -/

namespace Ree

open ThreeGroup Matrix
open scoped Classical

@[simp] theorem matrixGroupWeyl_inv (n : ℕ) : (matrixGroupWeyl n)⁻¹ = matrixGroupWeyl n :=
  inv_eq_of_mul_eq_one_left (matrixGroupWeyl_sq n)

noncomputable def oppositeBruhatBorel (n : ℕ) (u : ThreeGroup n (ReeField n)) : BorelGroup n :=
  ((matrixLeftBruhatEquiv n).symm
    (matrixGroupWeyl n * matrixGroupWild n u * matrixGroupWeyl n)).1

theorem oppositeBruhat_normal_form (n : ℕ) (u : ThreeGroup n (ReeField n)) (hu : u ≠ 1) :
    ∃ p : ThreeGroup n (ReeField n),
      matrixGroupWeyl n * matrixGroupWild n u * matrixGroupWeyl n =
        matrixGroupBorel n (oppositeBruhatBorel n u) * matrixGroupWeyl n * matrixGroupWild n p := by
  have he := (matrixLeftBruhatEquiv n).apply_symm_apply
    (matrixGroupWeyl n * matrixGroupWild n u * matrixGroupWeyl n)
  generalize hk : (matrixLeftBruhatEquiv n).symm
    (matrixGroupWeyl n * matrixGroupWild n u * matrixGroupWeyl n) = k at he
  rcases k with ⟨b,a⟩
  have hb : oppositeBruhatBorel n u = b := congrArg Prod.fst hk
  cases a with
  | none =>
    have hx : matrixGroupBorel n b = matrixGroupWeyl n * matrixGroupWild n u * matrixGroupWeyl n := by
      simpa [matrixCosetRep] using he
    have hv := congrArg Subtype.val hx
    have hm : reeWeylGL n * klmWildGL n u * reeWeylGL n ∈ (klmBorelGL n).range := by
      refine ⟨b,?_⟩
      simp only [Subgroup.coe_mul,matrixGroupWeyl_val,matrixGroupWild_val] at hv
      exact hv
    exact False.elim (hu ((reeWeyl_wild_mem_borel_iff n u).mp hm))
  | some p =>
    refine ⟨p⁻¹,?_⟩
    rw [hb]
    simpa [matrixCosetRep,_root_.mul_inv_rev,mul_assoc] using he.symm

end Ree
