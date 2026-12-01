/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BorelAbelianization
public import Ree.BorelUniqueness
public import Ladic.RegularDeterminant
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public noncomputable section

/-! # The determinant of the concrete Ree Borel module

Coordinate translation gives q regular tame summands. Since q is odd,
their determinant is the standard quadratic character of the residue field.
For n ≥ 1, the determinant on the entire Borel group factors through the
tame projection, so this also identifies the wild determinant as trivial.
-/

namespace Ree

open Representation

variable (n : ℕ) [Fintype (ReeField n)] [DecidableEq (ReeField n)]

/-- The sign of multiplication on the nonzero field elements is quadratic. -/
theorem regularSign_eq_quadratic :
    (Ladic.regularSign : (ReeField n)ˣ →* ℤˣ) = (quadraticChar (ReeField n)).toUnitHom := by
  have heven : Even (Fintype.card (ReeField n)ˣ) := by
    rw [Fintype.card_units, Fintype.card_eq_nat_card, reeField_card]
    obtain ⟨j,hj⟩ := odd_q n
    exact ⟨j, by omega⟩
  apply Ladic.regularSign_eq_of_nontrivial heven
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' (F := ReeField n)
    (by rw [ringChar.eq (ReeField n) 3]; norm_num)
  refine ⟨u, fun heq => ?_⟩
  have hc := congrArg (fun x : ℤˣ => (x : ℤ)) heq
  rw [MulChar.coe_toUnitHom, hu] at hc
  norm_num at hc

variable {E : Type} [Field E] (ψ : AddChar (ReeField n) E)

/-- The tame determinant is the quadratic character, for every additive ψ. -/
theorem borelRepresentation_tame_det (t : (ReeField n)ˣ) :
    LinearMap.det (borelRepresentation n ψ (borelTame n t)) =
      (quadraticChar (ReeField n) (t : ReeField n) : E) := by
  have hh := Ladic.det_regular_copies ((borelRepresentation n ψ).comp (borelTame n))
    (fun t f u x => borelRepresentation_tame n ψ t u x f) t
  change LinearMap.det (borelRepresentation n ψ (borelTame n t)) = _ at hh
  rw [Fintype.card_eq_nat_card, reeField_card, regularSign_eq_quadratic,
    MulChar.coe_toUnitHom] at hh
  rw [hh]
  rcases quadraticChar_dichotomy (F := ReeField n) t.ne_zero with ht | ht
  · simp [ht]
  · simpa only [ht, Int.cast_neg, Int.cast_one] using (odd_q n).neg_one_pow (α := E)

/-- The determinant on the full Borel group, with the n ≥ 1 range explicit. -/
theorem borelRepresentation_det (hn : 1 ≤ n) (g : BorelGroup n) :
    LinearMap.det (borelRepresentation n ψ g) =
      (quadraticChar (ReeField n) (g.right : ReeField n) : E) := by
  let χ : BorelGroup n →* Eˣ := (LinearMap.det.comp (borelRepresentation n ψ)).toHomUnits
  have hh := congrArg (fun u : Eˣ => (u : E)) (borel_hom_factors_tame χ hn g)
  change LinearMap.det (borelRepresentation n ψ g) =
    LinearMap.det (borelRepresentation n ψ (borelTame n g.right)) at hh
  rw [hh, borelRepresentation_tame_det]

/-- Every wild element has determinant one. -/
theorem borelRepresentation_wild_det (hn : 1 ≤ n) (g : ThreeGroup n (ReeField n)) :
    LinearMap.det (borelRepresentation n ψ (borelWild n g)) = 1 := by
  rw [borelRepresentation_det n ψ hn]
  simp [borelWild]

/-- If a line plus W has determinant one, its line action is quadratic. This lemma
does not assert the existence of a full Ree representation or a splitting. -/
theorem borel_line_of_prod_det_one (hn : 1 ≤ n) (ε : Representation E (BorelGroup n) E)
    (hdet : ∀ g, LinearMap.det ((ε.prod (borelRepresentation n ψ)) g) = 1)
    (g : BorelGroup n) :
    ε g = LinearMap.mulLeft E (quadraticChar (ReeField n) (g.right : ReeField n) : E) := by
  have hd := hdet g
  change LinearMap.det (LinearMap.prodMap (ε g) (borelRepresentation n ψ g)) = 1 at hd
  rw [LinearMap.det_prodMap, LinearMap.det_ring, borelRepresentation_det n ψ hn] at hd
  let c : E := (quadraticChar (ReeField n) (g.right : ReeField n) : E)
  have hs : c^2 = 1 := by
    dsimp [c]
    rw [← Int.cast_pow, quadraticChar_sq_one g.right.ne_zero, Int.cast_one]
  have hv : ε g 1 = c := by
    calc
      ε g 1 = ε g 1 * c^2 := by rw [hs, mul_one]
      _ = (ε g 1 * c) * c := by ring
      _ = c := by rw [hd, one_mul]
  apply LinearMap.ext
  intro x
  calc
    ε g x = x * ε g 1 := by simpa using (ε g).map_smul x (1 : E)
    _ = c*x := by rw [hv, mul_comm]

end Ree
