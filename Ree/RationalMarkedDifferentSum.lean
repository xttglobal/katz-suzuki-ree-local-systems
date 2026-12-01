/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalMarkedDifferentProduct
public import Ree.MarkedLowerRamification
public import Ladic.DifferentRamificationSum

/-! Hilbert's different formula for the constructed marked Borel DVR
extension, with its different ideal and valuation-defined groups. The
classical formula is recalled in Hansen–Pedersen (1993), p. 102; their
background references include Eichler and Serre's Local Fields. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open scoped Classical

def markedBorelDisplacement (n : ℕ) (g : BorelGroup n) : valuationRing n :=
  integralUniformizer n - integralAutomorphism n (borelGaloisEquiv n g) (integralUniformizer n)

theorem markedBorelDisplacement_membership (n i : ℕ) (g : BorelGroup n) :
    g ∈ markedLowerRamificationGroup n i ↔
      valuation n (markedBorelDisplacement n g : embeddedField n) ≤
        valuation n (uniformizer n)^(i+1) := by
  change LaurentTower.borelGaloisEquiv n g ∈ LaurentTower.lowerRamificationGroup n i ↔ _
  rw [LaurentTower.mem_lowerRamificationGroup_iff]
  have he : ((borelGaloisEquiv n g) (uniformizer n) : LaurentTower.Extension n) =
      (LaurentTower.borelGaloisEquiv n g) (LaurentTower.uniformizer n) :=
    restriction_commutes n (LaurentTower.borelGaloisEquiv n g) (uniformizer n)
  change _ ↔ LaurentTower.valuation n
    ((uniformizer n : LaurentTower.Extension n) -
      ((borelGaloisEquiv n g) (uniformizer n) : LaurentTower.Extension n)) ≤ _
  rw [he, uniformizer_coe, (LaurentTower.valuation n).map_sub_swap]
  rfl

theorem markedDifferent_eq_borel_product (n : ℕ) :
    letI := Fintype.ofFinite (BorelGroup n)
    differentIdeal (baseValuationRing n) (valuationRing n) =
      Ideal.span {∏ g ∈ Finset.univ.erase (1 : BorelGroup n), markedBorelDisplacement n g} := by
  classical
  letI := Fintype.ofFinite (BorelGroup n)
  letI := Fintype.ofFinite (embeddedField n ≃ₐ[Base n] embeddedField n)
  rw [markedDifferent_eq_displacement_product]
  congr 1
  apply congrArg Set.singleton
  symm
  apply Finset.prod_equiv (borelGaloisEquiv n).toEquiv
  · intro g
    simp
  · intro g _
    rfl

theorem markedDifferent_eq_lower_sum (n : ℕ) :
    differentIdeal (baseValuationRing n) (valuationRing n) =
      IsLocalRing.maximalIdeal (valuationRing n) ^
        (∑ i ∈ Finset.range (q n+3*h n+2),
          (Nat.card (markedLowerRamificationGroup n i) - 1)) := by
  letI := Fintype.ofFinite (BorelGroup n)
  rw [markedDifferent_eq_borel_product]
  exact Ladic.displacement_product_ideal (valuation n) (integralUniformizer n)
    (uniformizer_isUniformizer n) (markedBorelDisplacement n)
    (markedLowerRamificationGroup n) (q n+3*h n+2)
    (markedBorelDisplacement_membership n)
    (markedLowerRamificationGroup_trivial n _ le_rfl)

end Ree.RationalEquationField
