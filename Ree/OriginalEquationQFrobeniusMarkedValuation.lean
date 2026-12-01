/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalEquationSemilinearCurveAction
import Ree.OriginalFiniteEquationFieldAction
import Ree.RationalMarkedFunctionField
import Ladic.SchemeStalkAction

/-! The canonical q-coefficient action preserves the original marked
valuation ring. Its residue action is q-Frobenius on Ω. Consequently every
integral element of Fq(R,U,V) has residue in the same embedded Fq. This
gives the marked rational place of the finite equation model. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace CoordinateChange
open scoped Classical
set_option autoImplicit false

def originalEquationQFrobeniusMarkedRing (n : ℕ) : valuationRing n ≃+* valuationRing n :=
  ((markedStalkEquiv n).symm.trans
    (asIso (Ladic.stalkMapAt (originalEquationQFrobeniusCurve n).hom
      (markedPoint n) (markedPoint n) (originalEquationQFrobeniusCurve_markedPoint n))).commRingCatIsoToRingEquiv).trans (markedStalkEquiv n)

theorem originalEquationQFrobeniusMarkedRing_coe (n : ℕ) (x : valuationRing n) :
    (originalEquationQFrobeniusMarkedRing n x : embeddedField n) =
      originalEquationQFrobenius n x.val := by
  let C := originalEquationQFrobeniusCurve n
  let z := (markedStalkEquiv n).symm x
  have hg : C.hom (genericPoint (gluedScheme n)) = genericPoint (gluedScheme n) :=
    genericPoint_eq_of_isOpenImmersion C.hom
  have hf := Ladic.identifiedGeneric_functionFieldMap (equationFunctionFieldEquiv n)
    C.hom hg (originalEquationQFrobenius n).toRingHom
    (originalEquationSemilinearCurve_generic n (originalEquationQFrobeniusConstants n))
  have hs := Ladic.functionFieldMap_fixedStalk C.hom hg (markedPoint n)
    (originalEquationQFrobeniusCurve_markedPoint n)
  change (markedStalkEquiv n
    (Ladic.stalkMapAt C.hom (markedPoint n) (markedPoint n)
      (originalEquationQFrobeniusCurve_markedPoint n) z) : embeddedField n) = _
  calc
    _ = equationFunctionFieldEquiv n
        (algebraMap ((gluedScheme n).presheaf.stalk (markedPoint n))
          (gluedScheme n).functionField
          (Ladic.stalkMapAt C.hom (markedPoint n) (markedPoint n)
            (originalEquationQFrobeniusCurve_markedPoint n) z)) :=
      (markedStalk_to_functionField n _).symm
    _ = equationFunctionFieldEquiv n (Ladic.functionFieldMap C.hom hg
        (algebraMap ((gluedScheme n).presheaf.stalk (markedPoint n))
          (gluedScheme n).functionField z)) :=
      congrArg (equationFunctionFieldEquiv n) (RingHom.congr_fun hs z).symm
    _ = originalEquationQFrobenius n (equationFunctionFieldEquiv n
        (algebraMap ((gluedScheme n).presheaf.stalk (markedPoint n))
          (gluedScheme n).functionField z)) := RingHom.congr_fun hf _
    _ = originalEquationQFrobenius n (markedStalkEquiv n z : embeddedField n) :=
      congrArg (originalEquationQFrobenius n) (markedStalk_to_functionField n z)
    _ = originalEquationQFrobenius n x.val := by
      dsimp only [z]
      rw [RingEquiv.apply_symm_apply]

theorem originalEquationQFrobeniusMarkedRing_constant (n : ℕ) (a : LaurentTower.Constants n) :
    originalEquationQFrobeniusMarkedRing n (constantIntegralMap n a) =
      constantIntegralMap n (originalEquationQFrobeniusConstants n a) := by
  apply Subtype.ext
  rw [originalEquationQFrobeniusMarkedRing_coe]
  exact originalEquationConstantSemilinear_constant n (originalEquationQFrobeniusConstants n) a

theorem originalEquationQFrobeniusMarkedResidue (n : ℕ) (a : LaurentTower.Constants n) :
    IsLocalRing.ResidueField.mapEquiv (originalEquationQFrobeniusMarkedRing n)
      (residueMap n a) = residueMap n (originalEquationQFrobeniusConstants n a) := by
  change IsLocalRing.ResidueField.map (originalEquationQFrobeniusMarkedRing n : valuationRing n →+* valuationRing n)
      (IsLocalRing.residue (valuationRing n) (constantIntegralMap n a)) = _
  rw [IsLocalRing.ResidueField.map_residue]
  exact congrArg (IsLocalRing.residue (valuationRing n))
    (originalEquationQFrobeniusMarkedRing_constant n a)

theorem originalFiniteEquationField_qFrobenius_fixed (n : ℕ)
    (x : embeddedField n) (hx : x ∈ originalFiniteEquationField n) :
    originalEquationQFrobenius n x = x := by
  have hc := originalEquationConstantSemilinear_coordinates n (originalEquationQFrobeniusConstants n)
  apply IntermediateField.adjoin_induction (ReeField n)
    (p := fun z _ => originalEquationQFrobenius n z = z)
    (s := ({(coordinates n).R, (coordinates n).U, (coordinates n).V} : Set (embeddedField n)))
    _ _ _ _ _ hx
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact congrArg Coordinates.R hc
    · exact congrArg Coordinates.U hc
    · exact congrArg Coordinates.V hc
  · intro c
    change originalEquationQFrobenius n
      (algebraMap (LaurentTower.Constants n) (embeddedField n)
        (algebraMap (ReeField n) (LaurentTower.Constants n) c)) = _
    have he := originalEquationConstantSemilinear_constant n
      (originalEquationQFrobeniusConstants n)
      (algebraMap (ReeField n) (LaurentTower.Constants n) c)
    rw [originalEquationQFrobeniusConstants_finite] at he
    exact he
  · intro z w _ _ hz hw
    rw [map_add, hz, hw]
  · intro z _ hz
    rw [map_inv₀, hz]
  · intro z w _ _ hz hw
    rw [map_mul, hz, hw]

theorem originalFiniteEquation_integral_residue_finite (n : ℕ) (x : valuationRing n)
    (hx : x.val ∈ originalFiniteEquationField n) :
    ∃ c : ReeField n, IsLocalRing.residue (valuationRing n) x =
      residueMap n (algebraMap (ReeField n) (LaurentTower.Constants n) c) := by
  let a := (residueEquiv n).symm (IsLocalRing.residue (valuationRing n) x)
  have ha : residueMap n a = IsLocalRing.residue (valuationRing n) x :=
    (residueEquiv n).apply_symm_apply _
  have hxfix : originalEquationQFrobeniusMarkedRing n x = x := by
    apply Subtype.ext
    rw [originalEquationQFrobeniusMarkedRing_coe]
    exact originalFiniteEquationField_qFrobenius_fixed n x.val hx
  have hafix : originalEquationQFrobeniusConstants n a = a := by
    apply (residueMap n).injective
    calc
      residueMap n (originalEquationQFrobeniusConstants n a) =
          IsLocalRing.ResidueField.mapEquiv (originalEquationQFrobeniusMarkedRing n)
            (residueMap n a) := (originalEquationQFrobeniusMarkedResidue n a).symm
      _ = IsLocalRing.ResidueField.mapEquiv (originalEquationQFrobeniusMarkedRing n)
          (IsLocalRing.residue (valuationRing n) x) := congrArg _ ha
      _ = IsLocalRing.residue (valuationRing n)
          (originalEquationQFrobeniusMarkedRing n x) :=
        IsLocalRing.ResidueField.map_residue
          (originalEquationQFrobeniusMarkedRing n : valuationRing n →+* valuationRing n) x
      _ = IsLocalRing.residue (valuationRing n) x :=
        congrArg (IsLocalRing.residue (valuationRing n)) hxfix
      _ = residueMap n a := ha.symm
  letI : Fintype (ReeField n) := Fintype.ofFinite _
  have hcard : Fintype.card (ReeField n) = q n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 (2 * n + 1) (by omega)
  obtain ⟨c, hc⟩ := Ladic.finiteField_root_in_range
    (algebraMap (ReeField n) (LaurentTower.Constants n)) (a := a)
    (by rw [hcard]; change a ^ q n = a at hafix; exact hafix)
  exact ⟨c, ha.symm.trans (congrArg (residueMap n) hc.symm)⟩

end Ree.RationalEquationField
