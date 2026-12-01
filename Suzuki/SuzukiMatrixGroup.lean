/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.TwoGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public noncomputable section

/-! Suzuki's explicit four-dimensional realization of `Sz(q)` over the field
`𝔽_q`, `q = 2^(2n+1)`.

The three generator families are the ones of Suzuki's original paper, in the
normalization used by Alpöge–Katz–Navarro–O'Brien–Tiep: the unipotent
`S(a,b)`, the diagonal torus `M(t)`, and the Weyl element `w`.  The exponent
is `θ = 2 * h n = 2^(n+1)`, which satisfies `x ^ (θ * θ) = x ^ 2` on `𝔽_q`.

This module fixes the target group of the Suzuki conclusion by explicit
generators and proves the unipotent multiplication law, which pins the
normalization down. Simplicity and the order `q^2 (q^2+1) (q-1)` are not
proved here.
-/

namespace Suzuki

open Matrix

/-- Suzuki's exponent `θ = 2 * h n = 2 ^ (n+1)`. -/
def suzukiTheta (n : ℕ) : ℕ := 2 * h n

theorem suzukiTheta_eq (n : ℕ) : suzukiTheta n = 2 ^ (n + 1) := by
  rw [suzukiTheta, h, pow_succ]
  ring

theorem suzukiTheta_mul_self (n : ℕ) : suzukiTheta n * suzukiTheta n = q n * 2 := by
  rw [suzukiTheta, q_eq]
  ring

theorem h_mul_suzukiTheta (n : ℕ) : h n * suzukiTheta n = q n := by
  rw [suzukiTheta, q_eq]
  ring

section Ring

variable {k : Type*} [CommRing k]

/-- Suzuki's unipotent generator `S(a,b)`, a lower unitriangular matrix. -/
def suzukiUnipotentMatrix (n : ℕ) (a b : k) : Matrix (Fin 4) (Fin 4) k :=
  !![1, 0, 0, 0;
     a, 1, 0, 0;
     a ^ (suzukiTheta n + 1) + b, a ^ suzukiTheta n, 1, 0;
     a ^ (suzukiTheta n + 2) + a * b + b ^ suzukiTheta n, b, a, 1]

theorem suzukiUnipotentMatrix_zero (n : ℕ) :
    suzukiUnipotentMatrix (k := k) n 0 0 = 1 := by
  have hne : suzukiTheta n ≠ 0 := by simp [suzukiTheta, (h_pos n).ne']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [suzukiUnipotentMatrix, zero_pow, suzukiTheta, (h_pos n).ne']

/-- The Weyl element: the reversal permutation matrix. -/
def suzukiWeylMatrix (k : Type*) [CommRing k] : Matrix (Fin 4) (Fin 4) k :=
  !![0, 0, 0, 1;
     0, 0, 1, 0;
     0, 1, 0, 0;
     1, 0, 0, 0]

theorem suzukiWeylMatrix_mul_self : suzukiWeylMatrix k * suzukiWeylMatrix k = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [suzukiWeylMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- The diagonal torus element `M(t) = diag(t^(h+1), t^h, t^(-h), t^(-h-1))`. -/
def suzukiTorusMatrix (n : ℕ) (t : kˣ) : Matrix (Fin 4) (Fin 4) k :=
  Matrix.diagonal ![((t : k) ^ (h n + 1)), (t : k) ^ h n,
    ((↑t⁻¹ : k)) ^ h n, ((↑t⁻¹ : k)) ^ (h n + 1)]

theorem suzukiTorusMatrix_mul_inv (n : ℕ) (t : kˣ) :
    suzukiTorusMatrix n t * suzukiTorusMatrix n t⁻¹ = 1 := by
  rw [suzukiTorusMatrix, suzukiTorusMatrix, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;>
    simp [← mul_pow, Units.mul_inv, Units.inv_mul, inv_inv]

end Ring

section Field

variable {n : ℕ}

theorem suzukiField_pow_card (x : SuzukiField n) : x ^ q n = x := by
  letI := Fintype.ofFinite (SuzukiField n)
  have hc : Fintype.card (SuzukiField n) = q n := by
    rw [← Nat.card_eq_fintype_card]; exact field_card n
  rw [← hc]
  exact FiniteField.pow_card x

theorem add_pow_suzukiTheta (a b : SuzukiField n) :
    (a + b) ^ suzukiTheta n = a ^ suzukiTheta n + b ^ suzukiTheta n := by
  rw [suzukiTheta_eq]
  exact (iterateFrobenius (SuzukiField n) 2 (n + 1)).map_add a b

/-- The defining property of Suzuki's exponent: `θ² = 2` on `𝔽_q`. -/
theorem pow_suzukiTheta_suzukiTheta (x : SuzukiField n) :
    (x ^ suzukiTheta n) ^ suzukiTheta n = x ^ 2 := by
  rw [← pow_mul, suzukiTheta_mul_self, pow_mul, suzukiField_pow_card]

/-- `θ` is inverse to the repository's exponent `h` on `𝔽_q`. -/
theorem pow_h_suzukiTheta (x : SuzukiField n) : (x ^ h n) ^ suzukiTheta n = x := by
  rw [← pow_mul, h_mul_suzukiTheta, suzukiField_pow_card]

/-- Suzuki's unipotent multiplication law. This is what fixes the normalization
of `S(a,b)`; the resulting group law is `(a,b)(c,d) = (a+c, b+d+a c^θ)`. -/
theorem suzukiUnipotentMatrix_mul (a b c d : SuzukiField n) :
    suzukiUnipotentMatrix n a b * suzukiUnipotentMatrix n c d =
      suzukiUnipotentMatrix n (a + c) (b + d + a * c ^ suzukiTheta n) := by
  have h2 : (2 : SuzukiField n) = 0 := CharTwo.two_eq_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [suzukiUnipotentMatrix, Matrix.mul_apply, Fin.sum_univ_four, add_pow_suzukiTheta,
      pow_suzukiTheta_suzukiTheta, mul_pow, pow_succ] <;>
    first
      | ring1
      | linear_combination (-(a * c ^ suzukiTheta n)) * h2
      | linear_combination (-(a * a ^ suzukiTheta n * c + a * c * c ^ suzukiTheta n
          + a ^ 2 * c ^ suzukiTheta n + a ^ suzukiTheta n * c ^ 2)) * h2

theorem suzukiUnipotentMatrix_mul_inv (a b : SuzukiField n) :
    suzukiUnipotentMatrix n a b *
      suzukiUnipotentMatrix n a (b + a ^ (suzukiTheta n + 1)) = 1 := by
  rw [suzukiUnipotentMatrix_mul,
    show a + a = (0 : SuzukiField n) from CharTwo.add_self_eq_zero a,
    show b + (b + a ^ (suzukiTheta n + 1)) + a * a ^ suzukiTheta n = (0 : SuzukiField n) by
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, pow_succ,
        mul_comm (a ^ suzukiTheta n) a, CharTwo.add_self_eq_zero]]
  exact suzukiUnipotentMatrix_zero n

theorem suzukiUnipotentMatrix_inv_mul (a b : SuzukiField n) :
    suzukiUnipotentMatrix n a (b + a ^ (suzukiTheta n + 1)) *
      suzukiUnipotentMatrix n a b = 1 := by
  rw [suzukiUnipotentMatrix_mul,
    show a + a = (0 : SuzukiField n) from CharTwo.add_self_eq_zero a,
    show b + a ^ (suzukiTheta n + 1) + b + a * a ^ suzukiTheta n = (0 : SuzukiField n) by
      rw [add_right_comm b (a ^ (suzukiTheta n + 1)) b, CharTwo.add_self_eq_zero, zero_add,
        pow_succ,
        mul_comm (a ^ suzukiTheta n) a, CharTwo.add_self_eq_zero]]
  exact suzukiUnipotentMatrix_zero n

/-- The unipotent generator as an element of `GL₄(𝔽_q)`. -/
noncomputable def suzukiUnipotent (n : ℕ) (a b : SuzukiField n) : GL (Fin 4) (SuzukiField n) where
  val := suzukiUnipotentMatrix n a b
  inv := suzukiUnipotentMatrix n a (b + a ^ (suzukiTheta n + 1))
  val_inv := suzukiUnipotentMatrix_mul_inv a b
  inv_val := suzukiUnipotentMatrix_inv_mul a b

/-- The torus generator as an element of `GL₄(𝔽_q)`. -/
noncomputable def suzukiTorus (n : ℕ) (t : (SuzukiField n)ˣ) : GL (Fin 4) (SuzukiField n) where
  val := suzukiTorusMatrix n t
  inv := suzukiTorusMatrix n t⁻¹
  val_inv := suzukiTorusMatrix_mul_inv n t
  inv_val := by simpa using suzukiTorusMatrix_mul_inv n t⁻¹

/-- The Weyl generator as an element of `GL₄(𝔽_q)`. -/
noncomputable def suzukiWeyl (n : ℕ) : GL (Fin 4) (SuzukiField n) where
  val := suzukiWeylMatrix (SuzukiField n)
  inv := suzukiWeylMatrix (SuzukiField n)
  val_inv := suzukiWeylMatrix_mul_self
  inv_val := suzukiWeylMatrix_mul_self

/-- **The Suzuki simple group `Sz(q)`**, `q = 2^(2n+1)`, as the subgroup of
`GL₄(𝔽_q)` generated by Suzuki's three families of generators. -/
noncomputable def SuzukiSimpleGroup (n : ℕ) : Subgroup (GL (Fin 4) (SuzukiField n)) :=
  Subgroup.closure
    (Set.range (fun p : SuzukiField n × SuzukiField n => suzukiUnipotent n p.1 p.2) ∪
      Set.range (suzukiTorus n) ∪ {suzukiWeyl n})

theorem suzukiUnipotent_mem (a b : SuzukiField n) :
    suzukiUnipotent n a b ∈ SuzukiSimpleGroup n :=
  Subgroup.subset_closure (Or.inl (Or.inl ⟨(a, b), rfl⟩))

theorem suzukiTorus_mem (t : (SuzukiField n)ˣ) : suzukiTorus n t ∈ SuzukiSimpleGroup n :=
  Subgroup.subset_closure (Or.inl (Or.inr ⟨t, rfl⟩))

theorem suzukiWeyl_mem : suzukiWeyl n ∈ SuzukiSimpleGroup n :=
  Subgroup.subset_closure (Or.inr rfl)

/-- The repository's Suzuki 2-group, with its inverse-label convention
`(a,b)(c,d) = (a+c, b+d+a^h c)`, embeds in `Sz(q)` as the unipotent subgroup:
the twist `a ↦ a^h` converts the two conventions, because `h * θ = q`. -/
noncomputable def twoGroupToGL (n : ℕ) : TwoGroup n (SuzukiField n) →* GL (Fin 4) (SuzukiField n) where
  toFun g := suzukiUnipotent n (g.a ^ h n) g.b
  map_one' := by
    refine Units.ext ?_
    show suzukiUnipotentMatrix n ((1 : TwoGroup n (SuzukiField n)).a ^ h n)
      (1 : TwoGroup n (SuzukiField n)).b = 1
    rw [TwoGroup.one_a, TwoGroup.one_b, zero_pow (h_pos n).ne']
    exact suzukiUnipotentMatrix_zero n
  map_mul' g f := by
    refine Units.ext ?_
    show suzukiUnipotentMatrix n ((g * f).a ^ h n) (g * f).b =
      suzukiUnipotentMatrix n (g.a ^ h n) g.b * suzukiUnipotentMatrix n (f.a ^ h n) f.b
    rw [suzukiUnipotentMatrix_mul, pow_h_suzukiTheta, TwoGroup.mul_a, TwoGroup.mul_b,
      add_pow_h]

theorem twoGroupToGL_injective (n : ℕ) : Function.Injective (twoGroupToGL n) := by
  intro g f hgf
  have hval : suzukiUnipotentMatrix n (g.a ^ h n) g.b =
      suzukiUnipotentMatrix n (f.a ^ h n) f.b := congrArg Units.val hgf
  have ha : g.a ^ h n = f.a ^ h n := by
    have := congrArg (fun M : Matrix (Fin 4) (Fin 4) (SuzukiField n) => M 1 0) hval
    simpa [suzukiUnipotentMatrix] using this
  have hb : g.b = f.b := by
    have := congrArg (fun M : Matrix (Fin 4) (Fin 4) (SuzukiField n) => M 3 1) hval
    simpa [suzukiUnipotentMatrix] using this
  have hfrob : Function.Injective fun x : SuzukiField n => x ^ h n :=
    (iterateFrobenius (SuzukiField n) 2 n).injective
  exact TwoGroup.ext (hfrob ha) hb

theorem twoGroupToGL_mem (n : ℕ) (g : TwoGroup n (SuzukiField n)) :
    twoGroupToGL n g ∈ SuzukiSimpleGroup n :=
  suzukiUnipotent_mem _ _

/-- `θ(θ+1) = θ+2` as exponents on `𝔽_q`. -/
theorem pow_suzukiTheta_succ_suzukiTheta (x : SuzukiField n) :
    (x ^ (suzukiTheta n + 1)) ^ suzukiTheta n = x ^ (suzukiTheta n + 2) := by
  rw [← pow_mul, add_mul, one_mul, suzukiTheta_mul_self, pow_add, pow_mul,
    suzukiField_pow_card]
  ring

/-- **Conjugation by the torus.**  `M(t) S(a,b) M(t)^(-1) = S(t^(-1) a,
t^(-(θ+1)) b)`. -/
theorem suzukiTorusMatrix_conj (t : (SuzukiField n)ˣ) (a b : SuzukiField n) :
    suzukiTorusMatrix n t * suzukiUnipotentMatrix n a b * suzukiTorusMatrix n t⁻¹ =
      suzukiUnipotentMatrix n ((↑t⁻¹ : SuzukiField n) * a)
        ((↑t⁻¹ : SuzukiField n) ^ (suzukiTheta n + 1) * b) := by
  have hu : (t : SuzukiField n) ≠ 0 := t.ne_zero
  ext i j
  simp only [suzukiTorusMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [suzukiUnipotentMatrix, mul_pow, pow_suzukiTheta_succ_suzukiTheta,
      Units.val_inv_eq_inv_val, inv_pow] <;>
    field_simp <;>
    first
      | ring1
      | (rw [show suzukiTheta n = h n * 2 from by rw [suzukiTheta]; ring]; ring1)

theorem suzukiTorusMatrix_one : suzukiTorusMatrix n (1 : (SuzukiField n)ˣ) = 1 := by
  rw [suzukiTorusMatrix, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem suzukiTorusMatrix_mul (s t : (SuzukiField n)ˣ) :
    suzukiTorusMatrix n s * suzukiTorusMatrix n t = suzukiTorusMatrix n (s * t) := by
  rw [suzukiTorusMatrix, suzukiTorusMatrix, Matrix.diagonal_mul_diagonal, suzukiTorusMatrix]
  congr 1
  funext i
  fin_cases i <;> simp [mul_pow, inv_pow, mul_comm]

/-- The torus of `Sz(q)` as a homomorphism. -/
noncomputable def suzukiTorusHom (n : ℕ) : (SuzukiField n)ˣ →* GL (Fin 4) (SuzukiField n) where
  toFun := suzukiTorus n
  map_one' := Units.ext suzukiTorusMatrix_one
  map_mul' s t := Units.ext (suzukiTorusMatrix_mul s t).symm

end Field

end Suzuki
