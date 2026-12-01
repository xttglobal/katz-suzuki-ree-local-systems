/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerCoordinateAction

@[expose] public section

/-! Every pair of solutions of the Ree equations differs by exactly one wild
translation with Frobenius-fixed parameters. This describes solutions inside
a field; it does not assume or construct field automorphisms. -/

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

theorem lang_sub (n : ℕ) (a b : K) : lang n (a - b) = lang n a - lang n b := by
  simp only [lang, q, sub_pow_char_pow]
  ring

omit [CharP K 3] in
/-- The wild parameters are uniquely recoverable from their value on any
coordinate triple. This assertion does not require the tower equations. -/
theorem wild_injective (n : ℕ) (x : Coordinates K) :
    Function.Injective (fun p : Coordinates K => wild n p.R p.U p.V x) := by
  intro p t ht
  have hR : p.R = t.R := by
    have he := congrArg Coordinates.R ht
    exact add_left_cancel he
  have hU : p.U = t.U := by
    have he := congrArg Coordinates.U ht
    change x.U + p.R ^ h n * x.R + p.U = x.U + t.R ^ h n * x.R + t.U at he
    rw [hR] at he
    exact add_left_cancel he
  have hV : p.V = t.V := by
    have he := congrArg Coordinates.V ht
    change x.V + (2 * p.R ^ h n) * x.U + p.R ^ (2 * h n) * x.R + p.V =
      x.V + (2 * t.R ^ h n) * x.U + t.R ^ (2 * h n) * x.R + t.V at he
    rw [hR] at he
    exact add_left_cancel he
  exact Coordinates.ext hR hU hV

/-- The converse to `wild_solution`: every solution is a wild translate of
every other solution, with all three parameters fixed by q-Frobenius. -/
theorem solution_wild_exists (n : ℕ) (S : K) (x y : Coordinates K)
    (hx : IsSolution n S x) (hy : IsSolution n S y) :
    ∃ A B C : K, A ^ q n = A ∧ B ^ q n = B ∧ C ^ q n = C ∧
      wild n A B C x = y := by
  let A := y.R - x.R
  have hA : A ^ q n = A := by
    apply sub_eq_zero.mp
    change lang n (y.R - x.R) = 0
    rw [lang_sub, hy.1, hx.1, sub_self]
  let z := wild n A 0 0 x
  have hz : IsSolution n S z :=
    wild_solution n S A 0 0 x hA (zero_pow (q_pos n).ne') (zero_pow (q_pos n).ne') hx
  have hR : y.R = z.R := by
    dsimp [z, wild, A]
    ring
  let B := y.U - z.U
  let C := y.V - z.V
  have hB : B ^ q n = B := by
    apply sub_eq_zero.mp
    change lang n (y.U - z.U) = 0
    rw [lang_sub, hy.2.1, hz.2.1, hR, sub_self]
  have hC : C ^ q n = C := by
    apply sub_eq_zero.mp
    change lang n (y.V - z.V) = 0
    rw [lang_sub, hy.2.2, hz.2.2, hR, sub_self]
  refine ⟨A, B, C, hA, hB, hC, ?_⟩
  apply Coordinates.ext <;> dsimp [wild, A, B, C, z] <;> ring

/-- Existence and uniqueness of the three Frobenius-fixed parameters. -/
theorem solution_wild_exists_unique (n : ℕ) (S : K) (x y : Coordinates K)
    (hx : IsSolution n S x) (hy : IsSolution n S y) :
    ∃! p : Coordinates K, (p.R ^ q n = p.R ∧ p.U ^ q n = p.U ∧ p.V ^ q n = p.V) ∧
      wild n p.R p.U p.V x = y := by
  obtain ⟨A, B, C, hA, hB, hC, he⟩ := solution_wild_exists n S x y hx hy
  refine ⟨⟨A, B, C⟩, ⟨⟨hA, hB, hC⟩, he⟩, ?_⟩
  intro t ht
  exact wild_injective n x (ht.2.trans he.symm)

end Ree.CoordinateChange
