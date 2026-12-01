/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSemilinearData
import ReeOriginConstantTransition
import ReeCriticalConstantTransition
import ReePureTransitionPacket
import ReeAssembleChartTransitions

/-! A single compatible chart diagram for the original semilinear arrow
on the whole origin-and-critical family. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false
set_option maxRecDepth 1200
set_option Elab.async false
set_option synthInstance.maxHeartbeats 180000

private theorem chartSquare_of_restrictions {A B B' C : Type}
    [CommRing A] [CommRing B] [CommRing B'] [CommRing C]
    (g : C →+* C) (left : B →+* C) (right : B' →+* C)
    (rl : A →+* B) (rr : A →+* B') (u : A →+* A)
    (l r : A →+* C) (hl : left.comp rl = l) (hr : right.comp rr = r)
    (h : g.comp l = r.comp u) :
    g.comp (left.comp rl) = right.comp (rr.comp u) := by
  rw [hl, ← RingHom.comp_assoc, hr]
  exact h

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
    [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)
variable (units : ∀ x : k, x ≠ 0 → v (constants x) = 1)
variable (red : GaussSectionReduction v constants units)
variable (σ : L ≃+* L) (η : Lˣ)

local notation "s" => tower (originalClusterS n)
local notation "sv" => originalChartPoleUnit v tower ht
local notation "A" => OriginalLocalFourierProductAlgebra n s
local notation "cs" => geometryCentres hn tower
local notation "rs" => geometryScales hn v constants tower ht
local notation "e" => originalReeChosenModels hn v constants tower ht
local notation "M" => fun i => canonicalChartModel v constants (cs i) (rs i) A
  (ReeChartResidue n k i) units red (e i)

/-- Assemble a bounded model transition from its checked affine
restrictions and the compatibility of the chosen constant equations. -/
theorem chosenChartTransition_fromPure
    (hv : ∀ x : L, v (σ x) = v x)
    (fix : ∀ x : k, σ (constants x) = constants x)
    (ambient : A ≃+* A) (data : ReeTransitionData n)
    (originSquare :
      let X := originalOriginPureRestrict v n sv (geometryChart_pole_value v tower ht)
      (reeOriginPureAction v σ hv data.originSign data.originShift).toRingHom.comp X =
        X.comp ambient.toRingHom)
    (crit : ∀ i : ReeCriticalLabel n,
      let X := reeCriticalGaussianRestrict v n s
        (originalExactCriticalGaussian hn v constants tower ht (data.criticalPerm i))
      let Y := reeCriticalGaussianRestrict v n s (originalExactCriticalGaussian hn v constants tower ht i)
      (reeCriticalPureAction v σ hv (data.transverseSign i) (data.sheetSign i)
        (data.cubicShift i)).toRingHom.comp X = Y.comp ambient.toRingHom) :
    ∃ t : ChartModelTransition (M), t.ambient = ambient ∧ t.residual = data.residualAction k := by
  classical
  refine ⟨assembleReeChartTransition v constants units red A (ReeChartResidue n k) cs rs e
    data.chartPerm ambient σ hv fix data.sign (data.residueAction k) (data.residueAction_base k) ?_,
    rfl, rfl⟩
  intro i
  cases i with
  | none =>
    let Gc := reeOriginConstantModel v constants
    let X := originalOriginPureRestrict v n sv (geometryChart_pole_value v tower ht)
    have model := reeOriginConstantModel_natural v constants units σ hv fix data.originSign data.originShift
    have nat := transportReePureSquare Gc.toRingEquiv
      X X (reeOriginPureAction v σ hv data.originSign data.originShift) _ ambient model originSquare
    exact chartSquare_of_restrictions _ (e none).toRingHom (e none).toRingHom
      (originalReeChartRestriction hn v constants tower ht none)
      (originalReeChartRestriction hn v constants tower ht none) ambient.toRingHom _ _
      (originalReeChosenOriginRestriction hn v constants tower ht)
      (originalReeChosenOriginRestriction hn v constants tower ht) nat
  | some i =>
    let Gc := reeCriticalConstantModel v constants
    let X := reeCriticalGaussianRestrict v n s (originalExactCriticalGaussian hn v constants tower ht (data.criticalPerm i))
    let Y := reeCriticalGaussianRestrict v n s (originalExactCriticalGaussian hn v constants tower ht i)
    have model := reeCriticalConstantModel_natural v constants units σ hv fix
      (data.transverseSign i) (data.sheetSign i) (data.cubicShift i)
    have nat := transportReePureSquare Gc.toRingEquiv
      X Y (reeCriticalPureAction v σ hv (data.transverseSign i) (data.sheetSign i) (data.cubicShift i)) _ ambient model (crit i)
    exact chartSquare_of_restrictions _ (e (some (data.criticalPerm i))).toRingHom (e (some i)).toRingHom
      (originalReeChartRestriction hn v constants tower ht (some (data.criticalPerm i)))
      (originalReeChartRestriction hn v constants tower ht (some i)) ambient.toRingHom _ _
      (originalReeChosenCriticalRestriction hn v constants tower ht (data.criticalPerm i))
      (originalReeChosenCriticalRestriction hn v constants tower ht i) nat

/-- The checked original semilinear map transports every chosen
power-bounded model to the chosen model of its matching disc. -/
theorem originalReeSemilinearChartTransition
    (hv : ∀ x : L, v (σ x) = v x)
    (fix : ∀ x : k, σ (constants x) = constants x)
    (hσ : σ (tower (originalClusterS n)) = (η : L) * tower (originalClusterS n))
    (hη : η ^ (q n - 1) = 1) :
    ∃ t : ChartModelTransition (M),
      t.ambient = reeSemilinearChartAmbient v tower ht σ η hσ hη ∧
      t.residual = (originalReeSemilinearData hn v constants tower ht σ η hv hσ hη).residualAction k := by
  classical
  let ambient := reeSemilinearChartAmbient v tower ht σ η hσ hη
  let data := originalReeSemilinearData hn v constants tower ht σ η hv hσ hη
  have spec := originalReeSemilinearData_spec hn v constants tower ht σ η hv hσ hη
  have originSquare := spec.2.2.1
  have crit := spec.2.2.2
  exact chosenChartTransition_fromPure hn v constants tower ht units red σ hv fix ambient data
    originSquare (fun i => (crit i).2.2.2.2)

end Ree.LaurentTower
