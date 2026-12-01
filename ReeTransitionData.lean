/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianCompactActions
import ReeGaussianResidueActions
import ReeOriginResidueTransition
import ReeExactCriticalGauge
import ReeResidueProperLift

/-! The residue arrows are indexed by a permutation of the critical
labels and their transverse, sheet and cubic signs. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

structure ReeTransitionData (n : ℕ) where
  criticalPerm : Equiv.Perm (ReeCriticalLabel n)
  transverseSign : ReeCriticalLabel n → Bool
  sheetSign : ReeCriticalLabel n → Bool
  cubicShift : ReeCriticalLabel n → ZMod 3
  originSign : Bool
  originShift : ZMod 3

namespace ReeTransitionData
variable {n : ℕ} (data : ReeTransitionData n)

def chartPerm : Equiv.Perm (ChartLabels n) := Equiv.optionCongr data.criticalPerm

def sign : ChartLabels n → Bool := fun i => i.elim false data.transverseSign

variable (k : Type) [Field k] [CharP k 3]

def residueAction (i : ChartLabels n) :
    ReeChartResidue n k (data.chartPerm i) ≃+* ReeChartResidue n k i := by
  cases i with
  | none => exact reeOriginResidueTransition (k := k) data.originSign data.originShift
  | some i =>
    exact reeCriticalResidueAction k (data.transverseSign i) (data.sheetSign i)
      (data.cubicShift i)

theorem residueAction_base (i : ChartLabels n) (p : k[X]) :
    data.residueAction k i (algebraMap k[X] (ReeChartResidue n k (data.chartPerm i)) p) =
      algebraMap k[X] (ReeChartResidue n k i)
        (reeSignedPolynomial (RingEquiv.refl k) (data.sign i) p) := by
  cases i with
  | none => exact reeOriginResidueTransition_base data.originSign data.originShift p
  | some i =>
    exact reeCriticalResidueAction_base k (data.transverseSign i) (data.sheetSign i)
      (data.cubicShift i) p

def residualAction : ReeChartResidueProduct n k ≃+* ReeChartResidueProduct n k :=
  (RingEquiv.piCongrLeft' (ReeChartResidue n k) data.chartPerm.symm).trans
    (RingEquiv.piCongrRight (data.residueAction k))

private def criticalSheetPerm : Equiv.Perm (ReeCriticalLabel n × Bool) :=
  { toFun := fun (i, b) => (data.criticalPerm i, if data.sheetSign i then !b else b)
    invFun := fun (j, b) =>
      let i := data.criticalPerm.symm j
      (i, if data.sheetSign i then !b else b)
    left_inv := by
      rintro ⟨i,b⟩
      simp only [Equiv.symm_apply_apply]
      cases h : data.sheetSign i <;> cases b <;> simp [h]
    right_inv := by
      rintro ⟨j,b⟩
      simp only [Equiv.apply_symm_apply]
      cases h : data.sheetSign (data.criticalPerm.symm j) <;> cases b <;> simp [h] }

def gaussianPerm : Equiv.Perm (ReeGaussianLabels n) := Equiv.optionCongr data.criticalSheetPerm

def gaussianSign : ReeGaussianLabels n → Bool :=
  fun i => i.elim data.originSign (fun p => data.transverseSign p.1)

def gaussianCubic : ReeGaussianLabels n → Multiplicative (ZMod 3) :=
  fun i => Multiplicative.ofAdd (i.elim data.originShift (fun p => data.cubicShift p.1))

def compactPair :=
  reeResidueCompactPair (k := k) n data.gaussianPerm data.gaussianSign data.gaussianCubic

end ReeTransitionData

theorem reeSignedPolynomial_constant {k : Type} [Field k] (sign : Bool) (c : k) :
    reeSignedPolynomial (RingEquiv.refl k) sign (C c) = C c := by
  cases sign
  · change (C c).map (RingHom.id k) = C c
    rw [Polynomial.map_id]
  · change unitGaussCoupledPolynomialEquiv (RingEquiv.refl k) (C c) = C c
    rw [unitGaussCoupledPolynomial_apply, Polynomial.map_C, C_comp]
    rfl

theorem ReeTransitionData.residualConstants {n : ℕ} (data : ReeTransitionData n)
    {k : Type} [Field k] [CharP k 3] (x : k) :
    data.residualAction k (fun i => algebraMap k[X] (ReeChartResidue n k i) (C x)) =
      fun i => algebraMap k[X] (ReeChartResidue n k i) (C x) := by
  funext i
  change data.residueAction k i (algebraMap k[X] (ReeChartResidue n k (data.chartPerm i)) (C x)) =
    algebraMap k[X] (ReeChartResidue n k i) (C x)
  rw [data.residueAction_base k i, reeSignedPolynomial_constant]

/-- Lift the exact whole residue product arrow to the same proper curve. -/
theorem ReeTransitionData.compactPair_ofRingAction {n : ℕ} (data : ReeTransitionData n)
    {k : Type} [Field k] [CharP k 3] (extend : ExtendDisjointProperCurveAut k) :
    ∃ a : Katz.GaussChartSpecialization.CompactPairAut (reeResidueOpen n k),
      a.affine.hom = AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (data.residualAction k).toRingHom) :=
  reeResidueRingAction_compactPair n extend (data.residualAction k) (data.residualConstants (k := k))

end Ree.LaurentTower
