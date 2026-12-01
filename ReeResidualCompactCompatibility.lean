/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianRingCompatibility

/-! The affine part of the compact coproduct action is the spectrum of
the residual product action. -/
noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Ladic.GaussianProper
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (n : ℕ) (k : Type) [Field k] [CharP k 3]
local notation "B" => QuadraticASCurveAlgebra k
local notation "AA" => AffineAlgebra k
local notation "R" => ReeChartResidueProduct n k
local notation "U" => affine (K := k)

def reeResidueComponentProjection (i : ReeGaussianLabels n) : R →+* AA :=
  (asAffineEquiv (K := k)).toRingHom.comp
    ((Pi.evalRingHom (fun _ : ReeGaussianLabels n => B) i).comp (reeResiduesGaussian n k).toRingHom)

theorem reeResidueAffineUnion_ι_spec (i : ReeGaussianLabels n) :
    Sigma.ι (fun _ : ReeGaussianLabels n => U) i ≫ (reeResidueAffineUnion n k).hom =
      Spec.map (CommRingCat.ofHom (reeResidueComponentProjection n k i)) := by
  simp only [reeResidueAffineUnion, Iso.trans_hom, asIso_hom]
  let C₀ : ReeGaussianLabels n → CommRingCat := fun _ => CommRingCat.of AA
  let f := (reeResiduesGaussian n k).trans
    (RingEquiv.piCongrRight (fun _ : ReeGaussianLabels n => (asAffineEquiv (K := k)).toRingEquiv))
  change Sigma.ι (fun i => Spec (C₀ i)) i ≫ sigmaSpec C₀ ≫
    Spec.map (CommRingCat.ofHom f.toRingHom) = _
  rw [ι_sigmaSpec_assoc, ← Spec.map_comp]
  rfl

private theorem flatten_some (i : ReeCriticalLabel n) (b : Bool) (x : R) :
    reeResiduesGaussian n k x (some (i, b)) =
      if b then (x (some i)).2 else (x (some i)).1 := by
  cases b <;> rfl

variable {n} (data : ReeTransitionData n)

private theorem residualAction_some (i : ReeCriticalLabel n) (x : R) :
    data.residualAction k x (some i) = reeCriticalResidueAction k (data.transverseSign i)
      (data.sheetSign i) (data.cubicShift i) (x (some (data.criticalPerm i))) := rfl

/-- Flattening records exactly the Gaussian permutation on the critical
sheets and the same cubic shift and reflection on every component. -/
theorem reeResidualAction_gaussian (i : ReeGaussianLabels n) (x : R) :
    reeResiduesGaussian n k (data.residualAction k x) i =
      reeGaussianResidueRingAction k (data.gaussianSign i) (data.gaussianCubic i).toAdd
        (reeResiduesGaussian n k x (data.gaussianPerm i)) := by
  obtain _ | ⟨j, b⟩ := i
  · change originResidueGaussianEquiv k (reeOriginResidueTransition (k := k)
      data.originSign data.originShift (x none)) =
        reeGaussianResidueRingAction k data.originSign data.originShift (originResidueGaussianEquiv k (x none))
    exact reeOriginResidueGaussianCompatibility k data.originSign data.originShift (x none)
  · have hp : data.gaussianPerm (some (j, b)) =
      some (data.criticalPerm j, if data.sheetSign j then !b else b) := rfl
    rw [hp, flatten_some, flatten_some, residualAction_some]
    cases b <;> cases hs : data.sheetSign j <;>
      simp only [hs, Bool.not_true, Bool.not_false, if_true, if_false] <;>
      rfl

theorem reeResidualAction_componentProjection (i : ReeGaussianLabels n) :
    (reeResidueComponentProjection n k i).comp (data.residualAction k).toRingHom =
      (reeGaussianCompactRingAction (k := k) (data.gaussianSign i) (data.gaussianCubic i)).comp
        (reeResidueComponentProjection n k (data.gaussianPerm i)) := by
  apply RingHom.ext
  intro x
  change asAffineEquiv (K := k) (reeResiduesGaussian n k (data.residualAction k x) i) =
    reeGaussianCompactRingAction (k := k) (data.gaussianSign i) (data.gaussianCubic i)
      (asAffineEquiv (reeResiduesGaussian n k x (data.gaussianPerm i)))
  rw [reeResidualAction_gaussian k data i x]
  exact reeGaussianResidue_affineCompatibility k (data.gaussianSign i) (data.gaussianCubic i).toAdd _

/-- The compactification action lifts the exact ring action on the
residue spectrum. The proof reads each of the Gaussian component maps
through its projection. -/
theorem ReeTransitionData.compactPair_affine_eq :
    (data.compactPair k).affine.hom =
      Spec.map (CommRingCat.ofHom (data.residualAction k).toRingHom) := by
  apply (cancel_epi (reeResidueAffineUnion n k).hom).mp
  apply Sigma.hom_ext
  intro i
  rw [ReeTransitionData.compactPair, reeResidueCompactPair_affine_ι]
  rw [reeResidueAffineUnion_ι_spec n k (data.gaussianPerm i),
    ← Category.assoc (Sigma.ι _ i), reeResidueAffineUnion_ι_spec n k i]
  rw [reeGaussianCompactPair_affine, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f : R →+* AA => Spec.map (CommRingCat.ofHom f))
    (reeResidualAction_componentProjection k data i).symm

end Ree.LaurentTower
