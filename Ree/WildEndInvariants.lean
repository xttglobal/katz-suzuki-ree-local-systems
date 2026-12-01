/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.DegreeDLocalEnd

@[expose] public noncomputable section

/-! Endomorphism invariants of the degree-D Borel model under the wild group P,
its abelian subgroup Q={(0,B,C)}, and central translations Z. Their
dimensions are q, D, and 1+q^2*(q-1), respectively. These are computed from
character pairings, rather than assigned as numerical invariants. The three
subgroups still have to be identified with geometric ramification groups,
with the correct break lengths, before these dimensions give Swan.

The input character is classical: Brough–Schwabrow, Theorem 2.6, Table 2
(https://arxiv.org/pdf/1607.02000), together with the tame quadratic line.
-/

namespace Ree

open Representation Module ThreeGroup
open scoped Classical

/-- The abelian wild translations, in their additive coordinates. -/
def wildAbelianMap (n : ℕ) :
    Multiplicative (ReeField n × ReeField n) →* ThreeGroup n (ReeField n) where
  toFun x := ⟨0, x.toAdd.1, x.toAdd.2⟩
  map_one' := rfl
  map_mul' x y := by
    ext <;> simp

def borelAbelianMap (n : ℕ) :
    Multiplicative (ReeField n × ReeField n) →* BorelGroup n :=
  (borelWild n).comp (wildAbelianMap n)

theorem wildAbelianMap_range (n : ℕ) :
    (wildAbelianMap n).range = ThreeGroup.Qsub n (ReeField n) := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact ThreeGroup.mem_Qsub.mpr rfl
  · intro hg
    refine ⟨Multiplicative.ofAdd (g.B, g.C), ?_⟩
    exact ThreeGroup.ext (ThreeGroup.mem_Qsub.mp hg).symm rfl rfl

variable (n : ℕ) {E : Type} [Field E] [CharZero E] [Fintype (ReeField n)]
  (ψ : AddChar (ReeField n) E) (hψ : ψ.IsPrimitive)

/-- The correction to the constant character product on the central line. -/
def endTraceCorrection (c : ReeField n) : E :=
  (if c = 0 then (q n : E)^4 - 2*(q n : E)^3 + 2*(q n : E)^2 else 0) +
    ((q n : E)^2 - 2*(q n : E))

private theorem sum_endTraceCorrection :
    (∑ c : ReeField n, endTraceCorrection n (E := E) c) =
      (q n : E)^3 * ((q n : E)-1) := by
  have hc : Fintype.card (ReeField n) = q n := by
    rw [Fintype.card_eq_nat_card, reeField_card]
  simp only [endTraceCorrection, Finset.sum_add_distrib]
  simp [hc]
  <;> ring

include hψ in
/-- The character product, supported off its constant term only on Z. -/
theorem borelDegreeD_wild_character_product (g : ThreeGroup n (ReeField n)) :
    (borelDegreeD n ψ).character (borelWild n g) *
      (borelDegreeD n ψ).character (borelWild n g⁻¹) =
        1 + if g.A = 0 ∧ g.B = 0 then endTraceCorrection n (E := E) g.C else 0 := by
  rw [borelDegreeD_character n ψ hψ, borelDegreeD_character n ψ hψ]
  simp only [borelWild, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    Units.val_one, map_one, Int.cast_one, true_and]
  by_cases ha : g.A = 0
  · by_cases hb : g.B = 0
    · by_cases hc : g.C = 0
      · simp [ha, hb, hc, endTraceCorrection]
        <;> ring
      · simp [ha, hb, hc, endTraceCorrection]
        <;> ring
    · simp [ha, hb, endTraceCorrection]
  · simp [ha]

private theorem sum_wild_central [Fintype (ThreeGroup n (ReeField n))]
    (f : ReeField n → E) :
    (∑ g : ThreeGroup n (ReeField n),
      if g.A = 0 ∧ g.B = 0 then f g.C else 0) = ∑ c, f c := by
  calc
    _ = ∑ x : ReeField n × ReeField n × ReeField n,
        if x.1 = 0 ∧ x.2.1 = 0 then f x.2.2 else 0 :=
      Fintype.sum_equiv ThreeGroup.equivProd _ _ (fun _ => rfl)
    _ = _ := by simp [Fintype.sum_prod_type, ite_and]

include hψ in
theorem borelDegreeD_wildEnd_finrank :
    finrank E (IntertwiningMap ((borelDegreeD n ψ).comp (borelWild n))
      ((borelDegreeD n ψ).comp (borelWild n))) = q n := by
  letI : Fintype (ThreeGroup n (ReeField n)) :=
    Fintype.ofEquiv (ReeField n × ReeField n × ReeField n) ThreeGroup.equivProd.symm
  letI : Invertible (Nat.card (ThreeGroup n (ReeField n)) : E) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hs : (∑ g : ThreeGroup n (ReeField n),
      Representation.character ((borelDegreeD n ψ).comp (borelWild n)) g *
        Representation.character ((borelDegreeD n ψ).comp (borelWild n)) g⁻¹) =
      (q n : E)^3 + (q n : E)^3*((q n : E)-1) := by
    change (∑ g : ThreeGroup n (ReeField n),
      (borelDegreeD n ψ).character (borelWild n g) *
        (borelDegreeD n ψ).character (borelWild n g⁻¹)) = _
    simp_rw [borelDegreeD_wild_character_product n ψ hψ]
    rw [Finset.sum_add_distrib, sum_wild_central n,
      sum_endTraceCorrection]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_eq_nat_card, threeGroup_card, Nat.cast_pow]
  have hp := card_inv_mul_sum_char_mul_char_eq_finrank
    ((borelDegreeD n ψ).comp (borelWild n)) ((borelDegreeD n ψ).comp (borelWild n))
  rw [hs, threeGroup_card, Nat.cast_pow] at hp
  have hq : (q n : E) ≠ 0 := Nat.cast_ne_zero.mpr (q_pos n).ne'
  have he : ((q n : E)^3)⁻¹ *
      ((q n : E)^3 + (q n : E)^3*((q n : E)-1)) = (q n : E) := by
    field_simp
    <;> ring
  rw [he] at hp
  exact_mod_cast hp.symm

include hψ in
theorem borelDegreeD_abelianEnd_finrank :
    finrank E (IntertwiningMap ((borelDegreeD n ψ).comp (borelAbelianMap n))
      ((borelDegreeD n ψ).comp (borelAbelianMap n))) = D n := by
  let H := Multiplicative (ReeField n × ReeField n)
  have hcard : Nat.card H = q n ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_prod,
      Fintype.card_eq_nat_card, reeField_card]
    ring
  letI : Invertible (Nat.card H : E) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hs : (∑ g : H,
      Representation.character ((borelDegreeD n ψ).comp (borelAbelianMap n)) g *
        Representation.character ((borelDegreeD n ψ).comp (borelAbelianMap n)) g⁻¹) =
      (q n : E)^2 + (q n : E)^3*((q n : E)-1) := by
    have he (g : H) :
        Representation.character ((borelDegreeD n ψ).comp (borelAbelianMap n)) g *
          Representation.character ((borelDegreeD n ψ).comp (borelAbelianMap n)) g⁻¹ =
        1 + if g.toAdd.1 = 0 then endTraceCorrection n (E := E) g.toAdd.2 else 0 := by
      change (borelDegreeD n ψ).character (borelWild n (wildAbelianMap n g)) *
        (borelDegreeD n ψ).character (borelWild n (wildAbelianMap n g⁻¹)) = _
      rw [map_inv, borelDegreeD_wild_character_product n ψ hψ]
      change (1 : E) + (if (0 : ReeField n) = 0 ∧ g.toAdd.1 = 0 then
        endTraceCorrection n (E := E) g.toAdd.2 else 0) = _
      simp
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    have hz : (∑ g : H, if g.toAdd.1 = 0 then
        endTraceCorrection n (E := E) g.toAdd.2 else 0) =
        ∑ c : ReeField n, endTraceCorrection n (E := E) c := by
      calc
        _ = ∑ p : ReeField n × ReeField n,
            if p.1 = 0 then endTraceCorrection n (E := E) p.2 else 0 :=
          Fintype.sum_equiv Multiplicative.toAdd _ _ (fun _ => rfl)
        _ = _ := by simp [Fintype.sum_prod_type]
    rw [hz, sum_endTraceCorrection]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_eq_nat_card, hcard, Nat.cast_pow]
  have hp := card_inv_mul_sum_char_mul_char_eq_finrank
    ((borelDegreeD n ψ).comp (borelAbelianMap n))
    ((borelDegreeD n ψ).comp (borelAbelianMap n))
  rw [hs, hcard, Nat.cast_pow] at hp
  have hq : (q n : E) ≠ 0 := Nat.cast_ne_zero.mpr (q_pos n).ne'
  have hd : (D n : E) = (q n : E)^2 - (q n : E) + 1 := by
    rw [D_sub_one, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (q_pos n), Nat.cast_one]
    ring
  have he : ((q n : E)^2)⁻¹ *
      ((q n : E)^2 + (q n : E)^3*((q n : E)-1)) = (D n : E) := by
    rw [hd]
    field_simp
    <;> ring
  rw [he] at hp
  exact_mod_cast hp.symm

include hψ in
theorem borelDegreeD_centralEnd_finrank :
    finrank E (IntertwiningMap ((borelDegreeD n ψ).comp (borelCentral n))
      ((borelDegreeD n ψ).comp (borelCentral n))) = 1 + q n ^ 2 * (q n - 1) := by
  let H := Multiplicative (ReeField n)
  have hcard : Nat.card H = q n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      Fintype.card_eq_nat_card, reeField_card]
  letI : Invertible (Nat.card H : E) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hs : (∑ g : H,
      Representation.character ((borelDegreeD n ψ).comp (borelCentral n)) g *
        Representation.character ((borelDegreeD n ψ).comp (borelCentral n)) g⁻¹) =
      (q n : E) + (q n : E)^3*((q n : E)-1) := by
    have he (g : H) :
        Representation.character ((borelDegreeD n ψ).comp (borelCentral n)) g *
          Representation.character ((borelDegreeD n ψ).comp (borelCentral n)) g⁻¹ =
        1 + endTraceCorrection n (E := E) g.toAdd := by
      change (borelDegreeD n ψ).character (borelWild n (central g.toAdd)) *
        (borelDegreeD n ψ).character (borelWild n (central (-g.toAdd))) = _
      have hi : (central g.toAdd : ThreeGroup n (ReeField n))⁻¹ =
          central (-g.toAdd) := by ext <;> simp
      rw [← hi, borelDegreeD_wild_character_product n ψ hψ]
      simp
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    have hz : (∑ g : H, endTraceCorrection n (E := E) g.toAdd) =
        ∑ c : ReeField n, endTraceCorrection n (E := E) c :=
      Fintype.sum_equiv Multiplicative.toAdd _ _ (fun _ => rfl)
    rw [hz, sum_endTraceCorrection]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_eq_nat_card, hcard]
  have hp := card_inv_mul_sum_char_mul_char_eq_finrank
    ((borelDegreeD n ψ).comp (borelCentral n)) ((borelDegreeD n ψ).comp (borelCentral n))
  rw [hs, hcard] at hp
  have hq : (q n : E) ≠ 0 := Nat.cast_ne_zero.mpr (q_pos n).ne'
  have he : (q n : E)⁻¹ * ((q n : E) + (q n : E)^3*((q n : E)-1)) =
      (1 + q n ^ 2 * (q n - 1) : ℕ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (q_pos n), Nat.cast_one]
    field_simp
    <;> ring
  rw [he] at hp
  exact_mod_cast hp.symm

include hψ in
/-- The three internal-End invariant spaces used in a ramification
filtration calculation. This does not assign breaks to the three subgroups. -/
theorem borelDegreeD_wild_invariants_dimensions :
    finrank E (Representation.invariants (Representation.linHom
      ((borelDegreeD n ψ).comp (borelWild n))
      ((borelDegreeD n ψ).comp (borelWild n)))) = q n ∧
    finrank E (Representation.invariants (Representation.linHom
      ((borelDegreeD n ψ).comp (borelAbelianMap n))
      ((borelDegreeD n ψ).comp (borelAbelianMap n)))) = D n ∧
    finrank E (Representation.invariants (Representation.linHom
      ((borelDegreeD n ψ).comp (borelCentral n))
      ((borelDegreeD n ψ).comp (borelCentral n)))) = 1 + q n ^ 2 * (q n - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(Representation.invariantsEquivIntertwiningMap _ _).finrank_eq]
    exact borelDegreeD_wildEnd_finrank n ψ hψ
  · rw [(Representation.invariantsEquivIntertwiningMap _ _).finrank_eq]
    exact borelDegreeD_abelianEnd_finrank n ψ hψ
  · rw [(Representation.invariantsEquivIntertwiningMap _ _).finrank_eq]
    exact borelDegreeD_centralEnd_finrank n ψ hψ

end Ree
