/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalEquationSemilinearCurveAction
/-! The original degree-seven locus is preserved by prime coefficient Frobenius. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry CoordinateChange
set_option autoImplicit false
set_option maxHeartbeats 600000

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev primeConstants (n : ℕ) := frobeniusEquiv (LaurentTower.Constants n) 3
abbrev primeEquation (n : ℕ) := originalEquationConstantSemilinear n (primeConstants n)
abbrev primeEquationCurve (n : ℕ) := originalEquationSemilinearCurve n (primeConstants n)
private theorem primeEquation_q (n : ℕ) (x : embeddedField n) :
    primeEquation n (originalEquationQFrobenius n x) =
      originalEquationQFrobenius n (primeEquation n x) := by
  let a := primeConstants n
  let b := originalEquationQFrobeniusConstants n
  let f := originalEquationConstantSemilinear n a
  let g := originalEquationConstantSemilinear n b
  have hz : x ∈ IntermediateField.adjoin (LaurentTower.Constants n)
      ({(coordinates n).R, (coordinates n).U, (coordinates n).V} : Set (embeddedField n)) := by
    rw [coordinates_generate_constants]; trivial
  refine IntermediateField.adjoin_induction (LaurentTower.Constants n)
    (p := fun z _ => f (g z) = g (f z)) ?_ ?_ ?_ ?_ ?_ hz
  · intro z hz
    have hf := originalEquationConstantSemilinear_coordinates n a
    have hg := originalEquationConstantSemilinear_coordinates n b
    rcases hz with rfl | rfl | rfl
    · rw [show g _ = _ from congrArg Coordinates.R hg, show f _ = _ from congrArg Coordinates.R hf,
        show g _ = _ from congrArg Coordinates.R hg]
    · rw [show g _ = _ from congrArg Coordinates.U hg, show f _ = _ from congrArg Coordinates.U hf,
        show g _ = _ from congrArg Coordinates.U hg]
    · rw [show g _ = _ from congrArg Coordinates.V hg, show f _ = _ from congrArg Coordinates.V hf,
        show g _ = _ from congrArg Coordinates.V hg]
  · intro c
    change originalEquationConstantSemilinear n a (originalEquationConstantSemilinear n b _) =
      originalEquationConstantSemilinear n b (originalEquationConstantSemilinear n a _)
    simp only [originalEquationConstantSemilinear_constant]
    exact congrArg (algebraMap (LaurentTower.Constants n) (embeddedField n)) ((map_pow b c 3).symm)
  · intro u v _ _ hu hv
    simp only [map_add, hu, hv]
  · intro u _ hu
    simp only [map_inv₀, hu]
  · intro u v _ _ hu hv
    simp only [map_mul, hu, hv]

theorem primeEquationCurve_commute_q (n : ℕ) :
    (primeEquationCurve n).hom ≫ (originalEquationQFrobeniusCurve n).hom =
      (originalEquationQFrobeniusCurve n).hom ≫ (primeEquationCurve n).hom := by
  apply Ladic.hom_eq_of_iso_generic_eq (equationGenericIso n)
  change equationGenericPoint n ≫ ((primeEquationCurve n).hom ≫ (originalEquationQFrobeniusCurve n).hom) =
    equationGenericPoint n ≫ ((originalEquationQFrobeniusCurve n).hom ≫ (primeEquationCurve n).hom)
  have hp := originalEquationSemilinearCurve_generic n (primeConstants n)
  have hq := originalEquationSemilinearCurve_generic n (originalEquationQFrobeniusConstants n)
  change equationGenericPoint n ≫ (originalEquationQFrobeniusCurve n).hom = _ at hq
  rw [← Category.assoc, hp, Category.assoc, hq, ← Category.assoc (equationGenericPoint n)
    (originalEquationQFrobeniusCurve n).hom, hq, Category.assoc, hp,
    ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact primeEquation_q n

/-- Closed geometric points fixed by the seventh power but not by q-Frobenius.
The generic point is excluded by the second condition. -/
def originalSeventhLocus (n : ℕ) : Set (gluedScheme n) :=
  {x | ((originalEquationQFrobeniusCurve n).hom : gluedScheme n → gluedScheme n)^[7] x = x ∧
    (originalEquationQFrobeniusCurve n).hom x ≠ x}

theorem primeEquationCurve_seventh (n : ℕ) (x : gluedScheme n) :
    (primeEquationCurve n).hom x ∈ originalSeventhLocus n ↔ x ∈ originalSeventhLocus n := by
  let F : gluedScheme n → gluedScheme n := (primeEquationCurve n).hom
  let Q : gluedScheme n → gluedScheme n := (originalEquationQFrobeniusCurve n).hom
  have hc : Function.Commute Q F := fun y =>
    congrArg (fun f : gluedScheme n ⟶ gluedScheme n => f y) (primeEquationCurve_commute_q n)
  have inj : Function.Injective F := (primeEquationCurve n).hom.isOpenEmbedding.injective
  change (Q^[7] (F x) = F x ∧ Q (F x) ≠ F x) ↔ (Q^[7] x = x ∧ Q x ≠ x)
  rw [(hc.iterate_left 7) x, hc x]
  exact and_congr inj.eq_iff (not_congr inj.eq_iff)

end Ree.RationalEquationField
