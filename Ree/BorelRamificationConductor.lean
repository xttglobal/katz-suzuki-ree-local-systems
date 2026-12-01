/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BorelRamificationGroups

@[expose] public noncomputable section

/-! The finite lower-ramification sum of the degree-D Borel module. The
filtration comes from valuations on all integral elements of the Laurent
extension. The invariant dimensions come from its character. This is a
finite representation calculation, not yet a comparison with the geometric
Fourier sheaf or a proof of Grothendieck–Ogg–Shafarevich. The filtration is
classical Hansen–Pedersen Proposition 2, restated in Çakçak–Özbudak Theorem
3.1; character attribution is in WildEndInvariants.
-/

namespace Ree
open Representation Module
open scoped Classical

private def rangeIntertwiningEquiv {E G H V : Type*} [Field E] [Group G] [Group H]
    [AddCommGroup V] [Module E V] (f : H →* G) (ρ : Representation E G V) :
    IntertwiningMap (ρ.comp f) (ρ.comp f) ≃ₗ[E]
      IntertwiningMap (ρ.comp f.range.subtype) (ρ.comp f.range.subtype) where
  toFun T :=
    { toLinearMap := T.toLinearMap
      isIntertwining' := fun g => by
        obtain ⟨x, hx⟩ := g.property
        simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, hx] using
          T.isIntertwining' x }
  invFun T :=
    { toLinearMap := T.toLinearMap
      isIntertwining' := fun x => T.isIntertwining' (f.rangeRestrict x) }
  left_inv T := by apply IntertwiningMap.ext; rfl
  right_inv T := by apply IntertwiningMap.ext; rfl
  map_add' T U := by apply IntertwiningMap.ext; rfl
  map_smul' c T := by apply IntertwiningMap.ext; rfl

private theorem wild_range_card (n : ℕ) : Nat.card (borelWild n).range = q n^3 := by
  have hi : Function.Injective (borelWild n) := fun _ _ he =>
    congrArg SemidirectProduct.left he
  rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv, threeGroup_card]

private theorem abelian_range_card (n : ℕ) :
    Nat.card (borelAbelianMap n).range = q n^2 := by
  have hi : Function.Injective (borelAbelianMap n) := by
    intro x y he
    apply Multiplicative.toAdd.injective
    exact Prod.ext (congrArg (fun g : BorelGroup n => g.left.B) he)
      (congrArg (fun g : BorelGroup n => g.left.C) he)
  rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv]
  change Nat.card (ReeField n × ReeField n) = _
  rw [Nat.card_prod, reeField_card]
  ring

private theorem central_range_card (n : ℕ) :
    Nat.card (borelCentral n).range = q n := by
  have hi : Function.Injective (borelCentral n) := by
    intro x y he
    exact Multiplicative.toAdd.injective
      (congrArg (fun g : BorelGroup n => g.left.C) he)
  rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv]
  exact reeField_card n

/-- Sizes of the positive lower ramification groups through the last break. -/
theorem borelLowerRamificationGroup_card (n i : ℕ) (hi : 1 ≤ i)
    (hi' : i ≤ q n+3*h n+1) :
    Nat.card (borelLowerRamificationGroup n i) =
      if i ≤ 1 then q n^3 else if i ≤ 3*h n+1 then q n^2 else q n := by
  by_cases h1 : i ≤ 1
  · have : i = 1 := by omega
    subst i
    rw [borelLowerRamificationGroup_one, wild_range_card]
    simp
  · by_cases h2 : i ≤ 3*h n+1
    · rw [borelLowerRamificationGroup_abelian n i (by omega) h2, abelian_range_card]
      simp [h1, h2]
    · rw [borelLowerRamificationGroup_central n i (by omega) hi', central_range_card]
      simp [h1, h2]

variable (n : ℕ) {E : Type} [Field E] [CharZero E] [Fintype (ReeField n)]
  (ψ : AddChar (ReeField n) E) (hψ : ψ.IsPrimitive)

/-- Dimension of the End-invariants at a lower ramification level. -/
def borelLowerEndDimension (i : ℕ) : ℕ :=
  finrank E (IntertwiningMap
    ((borelDegreeD n ψ).comp (borelLowerRamificationGroup n i).subtype)
    ((borelDegreeD n ψ).comp (borelLowerRamificationGroup n i).subtype))

include hψ in
theorem borelLowerEndDimension_eq (i : ℕ) (hi : 1 ≤ i)
    (hi' : i ≤ q n+3*h n+1) :
    borelLowerEndDimension n ψ i =
      if i ≤ 1 then q n else if i ≤ 3*h n+1 then D n
      else 1+q n^2*(q n-1) := by
  unfold borelLowerEndDimension
  by_cases h1 : i ≤ 1
  · have : i = 1 := by omega
    subst i
    rw [borelLowerRamificationGroup_one,
      ← (rangeIntertwiningEquiv (borelWild n) (borelDegreeD n ψ)).finrank_eq,
      borelDegreeD_wildEnd_finrank n ψ hψ]
    simp
  · by_cases h2 : i ≤ 3*h n+1
    · rw [borelLowerRamificationGroup_abelian n i (by omega) h2,
        ← (rangeIntertwiningEquiv (borelAbelianMap n) (borelDegreeD n ψ)).finrank_eq,
        borelDegreeD_abelianEnd_finrank n ψ hψ]
      simp [h1, h2]
    · rw [borelLowerRamificationGroup_central n i (by omega) hi',
        ← (rangeIntertwiningEquiv (borelCentral n) (borelDegreeD n ψ)).finrank_eq,
        borelDegreeD_centralEnd_finrank n ψ hψ]
      simp [h1, h2]

/-- The usual lower-group weighted sum, with the proven last break as cutoff. -/
def borelDegreeDEndRamificationSum : ℚ :=
  ∑ i ∈ Finset.Ico 1 (q n+3*h n+2),
    (Nat.card (borelLowerRamificationGroup n i) : ℚ) / Nat.card (BorelGroup n) *
      ((D n : ℚ)^2 - borelLowerEndDimension n ψ i)

include hψ in
theorem borelDegreeDEndRamificationSum_blocks :
    borelDegreeDEndRamificationSum n ψ =
      (q n : ℚ)^3 / (q n^3*(q n-1)) * ((D n : ℚ)^2-q n) +
      (3*h n : ℕ) * ((q n : ℚ)^2 / (q n^3*(q n-1)) * ((D n : ℚ)^2-D n)) +
      (q n : ℚ) * ((q n : ℚ) / (q n^3*(q n-1)) *
        ((D n : ℚ)^2-(1+(q n : ℚ)^2*(q n-1)))) := by
  let f (i : ℕ) : ℚ :=
    (Nat.card (borelLowerRamificationGroup n i) : ℚ) / Nat.card (BorelGroup n) *
      ((D n : ℚ)^2 - borelLowerEndDimension n ψ i)
  have hb : (Nat.card (BorelGroup n) : ℚ) = (q n : ℚ)^3 * (q n-1) := by
    rw [borelGroup_card, borelOrder, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (q_pos n), Nat.cast_one]
  have hf (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ q n+3*h n+1) :
      f i = (if i ≤ 1 then (q n : ℚ)^3 else if i ≤ 3*h n+1 then (q n : ℚ)^2
        else q n) / ((q n : ℚ)^3*(q n-1)) *
        ((D n : ℚ)^2 - (if i ≤ 1 then (q n : ℚ) else if i ≤ 3*h n+1 then (D n : ℚ)
          else 1+(q n : ℚ)^2*(q n-1))) := by
    dsimp [f]
    rw [borelLowerRamificationGroup_card n i hi hi',
      borelLowerEndDimension_eq n ψ hψ i hi hi', hb]
    simp only [Nat.cast_ite, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (q_pos n), Nat.cast_one]
  have h12 : 2 ≤ 3*h n+2 := by omega
  have h23 : 3*h n+2 ≤ q n+3*h n+2 := by omega
  change (∑ i ∈ Finset.Ico 1 (q n+3*h n+2), f i) = _
  rw [← Finset.sum_Ico_consecutive f (by omega : 1 ≤ 2) (by omega : 2 ≤ q n+3*h n+2),
    ← Finset.sum_Ico_consecutive f h12 h23]
  have hP : (∑ i ∈ Finset.Ico 1 2, f i) =
      (q n : ℚ)^3 / (q n^3*(q n-1)) * ((D n : ℚ)^2-q n) := by
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
    rw [hf 1 le_rfl (by omega)]
    simp
  have hQ : (∑ i ∈ Finset.Ico 2 (3*h n+2), f i) =
      (3*h n : ℕ) * ((q n : ℚ)^2 / (q n^3*(q n-1)) * ((D n : ℚ)^2-D n)) := by
    have hp (i : ℕ) (hi : i ∈ Finset.Ico 2 (3*h n+2)) :
        f i = (q n : ℚ)^2 / (q n^3*(q n-1)) * ((D n : ℚ)^2-D n) := by
      rw [hf i (by have := (Finset.mem_Ico.mp hi).1; omega)
        (by have := (Finset.mem_Ico.mp hi).2; omega)]
      simp [show ¬ i ≤ 1 by have := (Finset.mem_Ico.mp hi).1; omega,
        show i ≤ 3*h n+1 by have := (Finset.mem_Ico.mp hi).2; omega]
    rw [Finset.sum_congr rfl hp]
    simp
  have hZ : (∑ i ∈ Finset.Ico (3*h n+2) (q n+3*h n+2), f i) =
      (q n : ℚ) * ((q n : ℚ) / (q n^3*(q n-1)) *
        ((D n : ℚ)^2-(1+(q n : ℚ)^2*(q n-1)))) := by
    have hp (i : ℕ) (hi : i ∈ Finset.Ico (3*h n+2) (q n+3*h n+2)) :
        f i = (q n : ℚ) / (q n^3*(q n-1)) *
          ((D n : ℚ)^2-(1+(q n : ℚ)^2*(q n-1))) := by
      rw [hf i (by have := (Finset.mem_Ico.mp hi).1; omega)
        (by have := (Finset.mem_Ico.mp hi).2; omega)]
      simp [show ¬ i ≤ 1 by have := (Finset.mem_Ico.mp hi).1; omega,
        show ¬ i ≤ 3*h n+1 by have := (Finset.mem_Ico.mp hi).1; omega]
    rw [Finset.sum_congr rfl hp]
    simp [show q n+3*h n+2-(3*h n+2) = q n by omega]
  rw [hP, hQ, hZ]
  ring

include hψ in
/-- The finite ramification sum is e*a², as required by rigidity. -/
theorem borelDegreeDEndRamificationSum_eq :
    borelDegreeDEndRamificationSum n ψ = (e n : ℚ)*(a n : ℚ)^2 := by
  rw [borelDegreeDEndRamificationSum_blocks n ψ hψ]
  have hq : (q n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q_pos n).ne'
  have hq1 : (q n : ℚ)-1 ≠ 0 := by
    have : 1 < q n := by have := h_pos n; have := q_eq n; nlinarith
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hd : (D n : ℚ) = (q n : ℚ)^2-q n+1 := by
    rw [D_sub_one, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (q_pos n), Nat.cast_one]
    ring
  have hea : (e n : ℚ)*(a n : ℚ) = D n := by exact_mod_cast (D_eq_e_mul_a n).symm
  have ha : (a n : ℚ) = q n+3*(h n : ℚ)+1 := by simp only [a, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hea2 : (e n : ℚ)*(a n : ℚ)^2 = (D n : ℚ)*(a n : ℚ) := by
    rw [pow_two, ← mul_assoc, hea]
  rw [hea2, ha, hd]
  push_cast
  field_simp
  <;> ring

end Ree
