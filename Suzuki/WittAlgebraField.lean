/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.ASAlgebraConjugation
import Suzuki.WittAlgebra
import Suzuki.RationalASObstruction

/-! If the first Artin–Schreier equation is irreducible over a field,
the second equation of the length-two Witt presentation remains
irreducible over that quadratic extension. Hence the Witt algebra is a
field of degree four.
-/

namespace Suzuki

section Conjugation

variable {A : Type*} [CommRing A] [Nontrivial A] [CharP A 2]

theorem wittSecondParameter_conjugate_sum (f : W₂ A) :
    asConjugation (f.coeff 0) (wittSecondParameter f) + wittSecondParameter f =
      algebraMap A (ASAlgebra (f.coeff 0)) (f.coeff 0) := by
  rw [wittSecondParameter, map_sub, map_sub, map_pow, map_pow,
    AlgEquiv.commutes, asConjugation_generator, ← asGenerator_equation]
  ring_nf
  simp [CharTwo.ofNat_eq_mod, CharTwo.sub_eq_add]

theorem as_root_eq_generator_or_add_one (a : A) [IsDomain (ASAlgebra a)]
    (x : ASAlgebra a) (hx : x ^ 2 + x = algebraMap A (ASAlgebra a) a) :
    x = asGenerator a ∨ x = asGenerator a + 1 := by
  have hh : (x + asGenerator a) * (x + asGenerator a + 1) = 0 := by
    calc
      _ = (x ^ 2 + x) + (asGenerator a ^ 2 + asGenerator a) := by
        rw [mul_add, ← pow_two, CharTwo.add_sq]
        ring
      _ = 0 := by rw [hx, asGenerator_equation, CharTwo.add_self_eq_zero]
  rcases mul_eq_zero.mp hh with h | h
  · exact Or.inl (CharTwo.add_eq_zero.mp h)
  · right
    apply CharTwo.add_eq_zero.mp
    simpa only [add_assoc] using h

theorem wittSecondParameter_not_AS (f : W₂ A) [IsDomain (ASAlgebra (f.coeff 0))] :
    ¬ ∃ v : ASAlgebra (f.coeff 0), v ^ 2 + v = wittSecondParameter f := by
  rintro ⟨v, hv⟩
  let τ := asConjugation (f.coeff 0)
  let t := τ v + v
  have ht : t ^ 2 + t = algebraMap A (ASAlgebra (f.coeff 0)) (f.coeff 0) := by
    calc
      _ = τ (v ^ 2 + v) + (v ^ 2 + v) := by
        dsimp [t]
        rw [CharTwo.add_sq, map_add, map_pow]
        ring
      _ = _ := by rw [hv]; exact wittSecondParameter_conjugate_sum f
  have hfix : τ t = t := by
    dsimp [t, τ]
    rw [map_add, asConjugation_apply_twice, add_comm]
  rcases as_root_eq_generator_or_add_one (f.coeff 0) t ht with h | h
  · rw [h] at hfix
    exact asConjugation_generator_ne (f.coeff 0) hfix
  · rw [h, map_add, map_one] at hfix
    exact asConjugation_generator_ne (f.coeff 0) (add_right_cancel hfix)

end Conjugation

variable {K : Type*} [Field K] [CharP K 2]

theorem wittSecondPolynomial_irreducible (f : W₂ K)
    [Fact (Irreducible (asPolynomial (f.coeff 0)))] :
    Irreducible (asPolynomial (wittSecondParameter f)) :=
  asPolynomial_irreducible_of_not_AS _ (wittSecondParameter_not_AS f)

@[implicit_reducible] noncomputable def wittAlgebraField (f : W₂ K)
    [Fact (Irreducible (asPolynomial (f.coeff 0)))] : Field (WittAlgebra f) := by
  letI : Fact (Irreducible (asPolynomial (wittSecondParameter f))) :=
    ⟨wittSecondPolynomial_irreducible f⟩
  infer_instance

theorem wittAlgebra_isDomain (f : W₂ K)
    (hf : Irreducible (asPolynomial (f.coeff 0))) : IsDomain (WittAlgebra f) := by
  letI : Fact (Irreducible (asPolynomial (f.coeff 0))) := ⟨hf⟩
  letI := wittAlgebraField f
  infer_instance

end Suzuki
