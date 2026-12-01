/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullActualStalkRamification
public import Mathlib.AlgebraicGeometry.ResidueField

/-! Full intrinsic indices on every original scheme point. The field-valued
point is the constructed canonical residue point. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry TopologicalSpace
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

theorem reeActualResiduePoint_apply (n : ℕ) (x : gluedScheme n) :
    (gluedScheme n).fromSpecResidueField x
      (IsLocalRing.closedPoint ((gluedScheme n).residueField x)) = x :=
  Scheme.fromSpecResidueField_apply x _

theorem reeFullQuotient_offMarked_actual_index_eq_intermediate (n : ℕ)
    (x : gluedScheme n)
    (hb : reeQuotientCurve n x ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n x ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) x =
      Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) (gluedCoverMap n x) := by
  have he := reeActualResiduePoint_apply n x
  have hp := reeFullQuotient_offMarked_stalk_index_eq_intermediate n (K := (gluedScheme n).residueField x)
    ((gluedScheme n).fromSpecResidueField x)
    ((congrArg (reeQuotientCurve n) he).trans_ne hb)
    ((congrArg (reeQuotientCurve n) he).trans_ne hx)
  exact (congrArg (Ladic.schemeStalkRamificationIndex (reeQuotientCurve n)) he).symm.trans
    (hp.trans (congrArg (fun y => Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (gluedCoverMap n y)) he))

theorem reeFullQuotient_offMarked_actual_branch_index (n : ℕ)
    (x : gluedScheme n)
    (hb : reeQuotientCurve n x ∈ reeIntermediateDifferentialBranchLocus n)
    (hx : reeQuotientCurve n x ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) x = e n := by
  have he := reeActualResiduePoint_apply n x
  have hp := reeFullQuotient_offMarked_branch_stalk_index n (K := (gluedScheme n).residueField x)
    ((gluedScheme n).fromSpecResidueField x)
    (Eq.mpr (congrArg (fun y => reeQuotientCurve n y ∈ reeIntermediateDifferentialBranchLocus n) he) hb)
    ((congrArg (reeQuotientCurve n) he).trans_ne hx)
  exact (congrArg (Ladic.schemeStalkRamificationIndex (reeQuotientCurve n)) he).symm.trans hp

theorem reeFullQuotient_zero_offMarked_actual_index_one (x : gluedScheme 0)
    (hb : reeQuotientCurve 0 x ≠ genericPoint (gluedBaseScheme 0))
    (hx : reeQuotientCurve 0 x ≠ reeQuotientCurve 0 (markedPoint 0)) :
    Ladic.schemeStalkRamificationIndex (reeQuotientCurve 0) x = 1 := by
  have he := reeActualResiduePoint_apply 0 x
  have hp := reeFullQuotient_zero_offMarked_stalk_index_one (K := (gluedScheme 0).residueField x)
    ((gluedScheme 0).fromSpecResidueField x)
    ((congrArg (reeQuotientCurve 0) he).trans_ne hb)
    ((congrArg (reeQuotientCurve 0) he).trans_ne hx)
  exact (congrArg (Ladic.schemeStalkRamificationIndex (reeQuotientCurve 0)) he).symm.trans hp

end Ree.RationalEquationField
