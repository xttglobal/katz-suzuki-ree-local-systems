/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossWildAffineAction
public import Ree.GrossAffineComplement

/-! The scheme-theoretic fixed locus of every nonidentity element of the
wild Ree subgroup has underlying set exactly the marked point. This
extends the marked-orbit calculation to the whole curve; it does not
classify the remaining tame branch orbit. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem reeWild_fixedLocus (n : ℕ) (a : ThreeGroup n (ReeField n)) (ha : a ≠ 1) :
    reeFixedLocus n (reeWildMatrix n a) = {markedPoint n} := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra he
    exact Set.disjoint_left.mp (reeWild_fixedLocus_disjoint_infinity n a ha) hx
      (ne_marked_mem_infinity_chart n x he)
  · rintro _ rfl
    exact markedPoint_mem_reeFixedLocus_borel n (borelWild n a)

theorem reeWild_fixedLocus_quotient_image (n : ℕ)
    (a : ThreeGroup n (ReeField n)) (ha : a ≠ 1) :
    reeQuotientCurve n '' reeFixedLocus n (reeWildMatrix n a) =
      {reeQuotientCurve n (markedPoint n)} := by
  rw [reeWild_fixedLocus n a ha, Set.image_singleton]

end Ree.RationalEquationField
