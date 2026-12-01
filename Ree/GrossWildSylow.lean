/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossMarkedOrbitCoordinates
public import Mathlib.GroupTheory.Sylow

/-! The matrix wild subgroup is a Sylow 3-subgroup. Consequently every element
of 3-power order is conjugate into this concrete subgroup. This uses the
previously proved matrix group order. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open scoped Pointwise

theorem reeWildMatrix_range_card (n : ℕ) :
    Nat.card (reeWildMatrix n).range = q n ^ 3 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective (reeWildMatrix_injective n)).toEquiv,
    threeGroup_card]

theorem reeWildMatrix_range_index (n : ℕ) :
    (reeWildMatrix n).range.index = (q n ^ 3 + 1) * (q n - 1) := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (q_pos n) 3)
  calc
    q n ^ 3 * (reeWildMatrix n).range.index = Nat.card (ReeMatrixGroup n) := by
      rw [← reeWildMatrix_range_card]
      exact (reeWildMatrix n).range.card_mul_index
    _ = q n ^ 3 * ((q n ^ 3 + 1) * (q n - 1)) := by
      rw [matrixGroup_card, reeOrder, mul_assoc]

theorem reeWildMatrix_range_index_not_dvd_three (n : ℕ) :
    ¬ 3 ∣ (reeWildMatrix n).range.index := by
  have hq : 3 ∣ q n := by
    exact dvd_pow_self 3 (by omega : 2 * n + 1 ≠ 0)
  have hq3 : 3 ∣ q n ^ 3 := hq.trans (dvd_pow_self _ (by decide : 3 ≠ 0))
  have hm := Nat.mod_eq_zero_of_dvd hq
  have hm3 := Nat.mod_eq_zero_of_dvd hq3
  have hpos := q_pos n
  have hleft : (q n ^ 3 + 1) % 3 = 1 := by omega
  have hright : (q n - 1) % 3 = 2 := by omega
  rw [reeWildMatrix_range_index]
  intro hd
  have he := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.mul_mod, hleft, hright] at he
  norm_num at he

def reeWildSylow (n : ℕ) : Sylow 3 (ReeMatrixGroup n) :=
  (IsPGroup.of_card (show Nat.card (reeWildMatrix n).range =
      3 ^ ((2 * n + 1) * 3) by rw [reeWildMatrix_range_card, q, pow_mul])).toSylow
    (reeWildMatrix_range_index_not_dvd_three n)

theorem reeThreePower_conjugate_wild (n : ℕ) (g : ReeMatrixGroup n)
    (hg : ∃ k : ℕ, orderOf g = 3 ^ k) :
    ∃ c : ReeMatrixGroup n, ∃ a : ThreeGroup n (ReeField n),
      g = c * reeWildMatrix n a * c⁻¹ := by
  obtain ⟨k, hk⟩ := hg
  have hp : IsPGroup 3 (Subgroup.zpowers g) := IsPGroup.of_card ((Nat.card_zpowers g).trans hk)
  obtain ⟨P, hP⟩ := hp.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq (ReeMatrixGroup n) (reeWildSylow n) P
  have hgP : g ∈ c • reeWildSylow n := hc ▸ hP (Subgroup.mem_zpowers g)
  change g ∈ MulAut.conj c • ((reeWildMatrix n).range : Set (ReeMatrixGroup n)) at hgP
  obtain ⟨b, ⟨a, rfl⟩, hb⟩ := Set.mem_smul_set.mp hgP
  exact ⟨c, a, hb.symm⟩

end Ree.RationalEquationField
