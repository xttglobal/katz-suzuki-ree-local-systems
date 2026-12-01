/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.SuzukiNorm
public import Suzuki.BorelSuzukiEmbedding

@[expose] public section

/-! **The Bruhat relation for `Sz(q)`.**

For `(a,b) ≠ (0,0)`, with `N = N(a,b)` the Suzuki norm,

  `w S(a,b) w = S(a₁,b₁) M(t) w S(a₂,b₂)`,
  `a₁ = (a^(θ+1)+b)/N,  a₂ = b/N,  b₂ = a/N,  b₁ = a₁^(θ+1) + b₂`,

and `t` any element with `t^(h+1) = N` (one exists, `exists_tame_pow`).  This is
the relation that makes `B ∪ B w B` closed under multiplication, hence the
Bruhat decomposition of `Sz(q)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Suzuki

open Matrix

variable {n : ℕ}

/-! Numerals in characteristic two, for the ring normaliser below. -/

theorem two_zero : (2 : SuzukiField n) = 0 := CharTwo.two_eq_zero
theorem three_one : (3 : SuzukiField n) = 1 := by
  linear_combination (two_zero (n := n))
theorem four_zero : (4 : SuzukiField n) = 0 := by
  linear_combination (2 : SuzukiField n) * (two_zero (n := n))
theorem five_one : (5 : SuzukiField n) = 1 := by
  linear_combination (2 : SuzukiField n) * (two_zero (n := n))
theorem six_zero : (6 : SuzukiField n) = 0 := by
  linear_combination (3 : SuzukiField n) * (two_zero (n := n))
theorem seven_one : (7 : SuzukiField n) = 1 := by
  linear_combination (3 : SuzukiField n) * (two_zero (n := n))
theorem eight_zero : (8 : SuzukiField n) = 0 := by
  linear_combination (4 : SuzukiField n) * (two_zero (n := n))
theorem ten_zero : (10 : SuzukiField n) = 0 := by
  linear_combination (5 : SuzukiField n) * (two_zero (n := n))
theorem twelve_zero : (12 : SuzukiField n) = 0 := by
  linear_combination (6 : SuzukiField n) * (two_zero (n := n))
theorem sixteen_zero : (16 : SuzukiField n) = 0 := by
  linear_combination (8 : SuzukiField n) * (two_zero (n := n))

/-- Ring normalisation in characteristic two: `ring_nf` followed by killing the
even numerals it leaves behind. -/
syntax "char_two_ring" : tactic
macro_rules
  | `(tactic| char_two_ring) =>
    `(tactic| (ring_nf; simp [two_zero, three_one, four_zero, five_one, six_zero, seven_one,
        eight_zero, ten_zero, twelve_zero, sixteen_zero]))

/-- `w S(a,b) w` is the transposed unipotent. -/
theorem weyl_conj_unipotent (a b : SuzukiField n) :
    suzukiWeylMatrix (SuzukiField n) * suzukiUnipotentMatrix n a b *
        suzukiWeylMatrix (SuzukiField n)
      = !![1, a, b, suzukiNorm n a b;
           0, 1, a ^ suzukiTheta n, a ^ (suzukiTheta n + 1) + b;
           0, 0, 1, a;
           0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [suzukiWeylMatrix, suzukiUnipotentMatrix, suzukiNorm, Matrix.mul_apply,
      Fin.sum_univ_four] <;> ring

/-- `M(t) w` is antidiagonal. -/
theorem torus_mul_weyl (t : (SuzukiField n)ˣ) :
    suzukiTorusMatrix n t * suzukiWeylMatrix (SuzukiField n)
      = !![0, 0, 0, (t : SuzukiField n) ^ (h n + 1);
           0, 0, (t : SuzukiField n) ^ h n, 0;
           0, ((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) ^ h n, 0, 0;
           ((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) ^ (h n + 1), 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [suzukiWeylMatrix, suzukiTorusMatrix, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.diagonal]

/-- The Weyl element inverts the torus: `w M(t) w = M(t⁻¹)`. -/
theorem weyl_conj_torus (t : (SuzukiField n)ˣ) :
    suzukiWeylMatrix (SuzukiField n) * suzukiTorusMatrix n t *
        suzukiWeylMatrix (SuzukiField n)
      = suzukiTorusMatrix n t⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [suzukiWeylMatrix, suzukiTorusMatrix, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.diagonal, Matrix.vecHead, Matrix.vecTail]

/-- The three torus facts used by the Bruhat identity: with `t^(h+1) = N`,
`t^h N = N^θ`, `(t⁻¹)^h N^θ = N` and `(t⁻¹)^(h+1) N = 1`. -/
theorem torus_pow_theta {a b : SuzukiField n} (t : (SuzukiField n)ˣ)
    (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    (t : SuzukiField n) ^ h n * suzukiNorm n a b = (suzukiNorm n a b) ^ suzukiTheta n := by
  have e1 : (h n + 1) * suzukiTheta n = q n + suzukiTheta n := by
    rw [add_mul, one_mul, h_mul_suzukiTheta]
  have e2 : h n + (h n + 1) = suzukiTheta n + 1 := by
    rw [suzukiTheta]; ring
  calc (t : SuzukiField n) ^ h n * suzukiNorm n a b
      = (t : SuzukiField n) ^ h n * (t : SuzukiField n) ^ (h n + 1) := by rw [ht]
    _ = (t : SuzukiField n) ^ (h n + (h n + 1)) := (pow_add _ _ _).symm
    _ = (t : SuzukiField n) ^ (suzukiTheta n + 1) := by rw [e2]
    _ = (t : SuzukiField n) ^ suzukiTheta n * (t : SuzukiField n) := by rw [pow_succ]
    _ = (t : SuzukiField n) ^ q n * (t : SuzukiField n) ^ suzukiTheta n := by
          rw [suzukiField_pow_card]; ring
    _ = (t : SuzukiField n) ^ (q n + suzukiTheta n) := by rw [pow_add]
    _ = (t : SuzukiField n) ^ ((h n + 1) * suzukiTheta n) := by rw [e1]
    _ = ((t : SuzukiField n) ^ (h n + 1)) ^ suzukiTheta n := by rw [pow_mul]
    _ = (suzukiNorm n a b) ^ suzukiTheta n := by rw [ht]

theorem torus_inv_pow {a b : SuzukiField n} (t : (SuzukiField n)ˣ)
    (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    ((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) ^ h n * (suzukiNorm n a b) ^ suzukiTheta n
      = suzukiNorm n a b := by
  have hmul : ((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) ^ h n * (t : SuzukiField n) ^ h n = 1 := by
    rw [← mul_pow]
    simp
  calc ((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) ^ h n * (suzukiNorm n a b) ^ suzukiTheta n
      = ((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) ^ h n *
          ((t : SuzukiField n) ^ h n * suzukiNorm n a b) := by rw [torus_pow_theta t ht]
    _ = (((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) ^ h n * (t : SuzukiField n) ^ h n)
          * suzukiNorm n a b := by ring
    _ = suzukiNorm n a b := by rw [hmul, one_mul]

theorem torus_inv_pow_succ {a b : SuzukiField n} (t : (SuzukiField n)ˣ)
    (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    ((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) ^ (h n + 1) * suzukiNorm n a b = 1 := by
  rw [← ht, ← mul_pow]
  simp

/-- Left side of the cleared Bruhat relation. -/
noncomputable def bruhatCoreLeft (a b : SuzukiField n) : Matrix (Fin 4) (Fin 4) (SuzukiField n) :=
  (!![1, a, b, suzukiNorm n a b;
        0, 1, a ^ suzukiTheta n, a ^ (suzukiTheta n + 1) + b;
        0, 0, 1, a;
        0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) (SuzukiField n))
      * suzukiUnipotentMatrix n (b / suzukiNorm n a b)
          (a / suzukiNorm n a b + (b / suzukiNorm n a b) ^ (suzukiTheta n + 1))

/-- Right side of the cleared Bruhat relation. -/
noncomputable def bruhatCoreRight (a b : SuzukiField n) (t : (SuzukiField n)ˣ) :
    Matrix (Fin 4) (Fin 4) (SuzukiField n) :=
  suzukiUnipotentMatrix n ((a ^ (suzukiTheta n + 1) + b) / suzukiNorm n a b)
        (a / suzukiNorm n a b
          + ((a ^ (suzukiTheta n + 1) + b) / suzukiNorm n a b) ^ (suzukiTheta n + 1))
      * (suzukiTorusMatrix n t * suzukiWeylMatrix (SuzukiField n))

private theorem bruhat_core_00 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 0 0 = bruhatCoreRight a b t 0 0 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

private theorem bruhat_core_01 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 0 1 = bruhatCoreRight a b t 0 1 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

private theorem bruhat_core_02 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 0 2 = bruhatCoreRight a b t 0 2 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

private theorem bruhat_core_03 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 0 3 = bruhatCoreRight a b t 0 3 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

private theorem bruhat_core_10 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 1 0 = bruhatCoreRight a b t 1 0 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

private theorem bruhat_core_11 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 1 1 = bruhatCoreRight a b t 1 1 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

private theorem bruhat_core_12 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 1 2 = bruhatCoreRight a b t 1 2 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

private theorem bruhat_core_13 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 1 3 = bruhatCoreRight a b t 1 3 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

private theorem bruhat_core_20 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 2 0 = bruhatCoreRight a b t 2 0 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

private theorem bruhat_core_21 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 2 1 = bruhatCoreRight a b t 2 1 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

private theorem bruhat_core_22 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 2 2 = bruhatCoreRight a b t 2 2 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

private theorem bruhat_core_23 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 2 3 = bruhatCoreRight a b t 2 3 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

private theorem bruhat_core_30 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 3 0 = bruhatCoreRight a b t 3 0 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

private theorem bruhat_core_31 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 3 1 = bruhatCoreRight a b t 3 1 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

private theorem bruhat_core_32 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 3 2 = bruhatCoreRight a b t 3 2 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

private theorem bruhat_core_33 (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    bruhatCoreLeft a b 3 3 = bruhatCoreRight a b t 3 3 := by
  have hN : suzukiNorm n a b ≠ 0 := suzukiNorm_ne_zero hab
  have hth := torus_pow_theta t ht
  have hthinv := torus_inv_pow t ht
  have hd3 := torus_inv_pow_succ t ht
  have hNt : (suzukiNorm n a b) ^ suzukiTheta n ≠ 0 := pow_ne_zero _ hN
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  rw [suzukiNorm_pow_theta] at hth hthinv
  rw [suzukiNorm_eq] at hth hthinv hd3 ht
  unfold bruhatCoreLeft bruhatCoreRight
  rw [torus_mul_weyl]
  simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals (try simp only [div_pow, mul_pow, add_pow_suzukiTheta, pow_succ,
    pow_suzukiTheta_suzukiTheta])
  all_goals (try field_simp)
  all_goals (try simp only [suzukiNorm_pow_theta])
  all_goals (try simp only [suzukiNorm_eq])
  all_goals
    first
      | (char_two_ring; done)
      | (linear_combination (norm := char_two_ring) hth; done)
      | (linear_combination (norm := char_two_ring) hthinv; done)
      | (linear_combination (norm := char_two_ring) hd3; done)
      | (linear_combination (norm := char_two_ring) ht; done)
      | (linear_combination (norm := char_two_ring) (-ht); done)
      | (linear_combination (norm := char_two_ring) (-hth); done)
      | (linear_combination (norm := char_two_ring) (-hthinv); done)
      | (linear_combination (norm := char_two_ring) (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a ^ 2 * a ^ suzukiTheta n + b ^ suzukiTheta n) * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * hth; done)
      | (linear_combination (norm := char_two_ring) b * hth; done)
      | (linear_combination (norm := char_two_ring)
          (a * a ^ suzukiTheta n + b) * ht; done)
      | (linear_combination (norm := char_two_ring) (a * (a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2)) * ht; done)
      | (linear_combination (norm := char_two_ring) ((a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2) * (a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n)) * ht; done)
      | (linear_combination (norm := char_two_ring) (-hd3); done)

/-- **The Bruhat relation, cleared form.**  `Y · S(a₂,b₂)⁻¹ = S(a₁,b₁) · M(t) · w`
with `Y = w S(a,b) w`. -/
theorem bruhat_core (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    (!![1, a, b, suzukiNorm n a b;
        0, 1, a ^ suzukiTheta n, a ^ (suzukiTheta n + 1) + b;
        0, 0, 1, a;
        0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) (SuzukiField n))
      * suzukiUnipotentMatrix n (b / suzukiNorm n a b)
          (a / suzukiNorm n a b + (b / suzukiNorm n a b) ^ (suzukiTheta n + 1))
    = suzukiUnipotentMatrix n ((a ^ (suzukiTheta n + 1) + b) / suzukiNorm n a b)
        (a / suzukiNorm n a b
          + ((a ^ (suzukiTheta n + 1) + b) / suzukiNorm n a b) ^ (suzukiTheta n + 1))
      * (suzukiTorusMatrix n t * suzukiWeylMatrix (SuzukiField n)) := by
  change bruhatCoreLeft a b = bruhatCoreRight a b t
  ext i j
  fin_cases i <;> fin_cases j
  · exact bruhat_core_00 a b hab t ht
  · exact bruhat_core_01 a b hab t ht
  · exact bruhat_core_02 a b hab t ht
  · exact bruhat_core_03 a b hab t ht
  · exact bruhat_core_10 a b hab t ht
  · exact bruhat_core_11 a b hab t ht
  · exact bruhat_core_12 a b hab t ht
  · exact bruhat_core_13 a b hab t ht
  · exact bruhat_core_20 a b hab t ht
  · exact bruhat_core_21 a b hab t ht
  · exact bruhat_core_22 a b hab t ht
  · exact bruhat_core_23 a b hab t ht
  · exact bruhat_core_30 a b hab t ht
  · exact bruhat_core_31 a b hab t ht
  · exact bruhat_core_32 a b hab t ht
  · exact bruhat_core_33 a b hab t ht

/-- **The Bruhat relation.**  For `(a,b) ≠ (0,0)` and any `t` with
`t^(h+1) = N(a,b)`,

  `w S(a,b) w = S(a₁,b₁) M(t) w S(a₂,b₂)`

with `a₁ = (a^(θ+1)+b)/N`, `a₂ = b/N`, `b₂ = a/N`, `b₁ = b₂ + a₁^(θ+1)`.
So `w S(a,b) w` lies in `B w B` whenever `S(a,b) ≠ 1`. -/
theorem suzuki_bruhat (a b : SuzukiField n) (hab : ¬(a = 0 ∧ b = 0))
    (t : (SuzukiField n)ˣ) (ht : (t : SuzukiField n) ^ (h n + 1) = suzukiNorm n a b) :
    suzukiWeylMatrix (SuzukiField n) * suzukiUnipotentMatrix n a b *
        suzukiWeylMatrix (SuzukiField n)
      = suzukiUnipotentMatrix n ((a ^ (suzukiTheta n + 1) + b) / suzukiNorm n a b)
          (a / suzukiNorm n a b
            + ((a ^ (suzukiTheta n + 1) + b) / suzukiNorm n a b) ^ (suzukiTheta n + 1))
        * suzukiTorusMatrix n t * suzukiWeylMatrix (SuzukiField n)
        * suzukiUnipotentMatrix n (b / suzukiNorm n a b) (a / suzukiNorm n a b) := by
  have hinv := suzukiUnipotentMatrix_inv_mul (n := n) (b / suzukiNorm n a b)
    (a / suzukiNorm n a b)
  have hcore := congrArg
    (fun M : Matrix (Fin 4) (Fin 4) (SuzukiField n) =>
      M * suzukiUnipotentMatrix n (b / suzukiNorm n a b) (a / suzukiNorm n a b))
    (bruhat_core a b hab t ht)
  simp only [mul_assoc] at hcore
  rw [hinv, mul_one] at hcore
  rw [weyl_conj_unipotent]
  simp only [mul_assoc]
  exact hcore

end Suzuki
