/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOriginalInertiaIrreducible
import SuzukiKatzPointedAffineImage
import SuzukiClosureInertiaIrreducible

/-! Irreducibility on the original local Fourier representation implies
both inertia irreducibility inputs in the descended Suzuki chart. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Katz Katz.WittAiry Module Representation
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 4500

private theorem irreducibleAcrossKummer {T Γ Δ H I Z A V W : Type*} [Field T]
    [Group Γ] [Group Δ] [Group H] [Group I] [Group Z] [Group A]
    [AddCommGroup V] [Module T V] [Nontrivial V] [AddCommGroup W] [Module T W]
    (d : Γ →* Z) (Dgm : KummerAffineGroupDiagram (K := Δ) (A := A) d) (i : I →* Γ)
    (p : A →* H) (r : Representation T Γ V) (s : Representation T H W)
    (iso : Nonempty (Representation.Equiv (r.comp Dgm.cover) ((s.comp p).comp Dgm.fill)))
    (irr : Representation.IsIrreducible (s.comp (p.comp (Dgm.fillKernel.comp (kummerInertia d i))))) :
    Representation.IsIrreducible (r.comp i) := by
  obtain ⟨e⟩ := equivOnCoverKernel d Dgm.identify Dgm.cover Dgm.fill Dgm.overCover r (s.comp p) iso
  let up := kummerInertia d i
  let j := (d.comp i).ker.subtype
  let e' : Representation.Equiv ((r.comp i).comp j) (s.comp (p.comp (Dgm.fillKernel.comp up))) :=
    Representation.Equiv.mk e.toLinearEquiv (fun a => e.toIntertwiningMap.isIntertwining' (up a))
  letI := irr
  letI : Representation.IsIrreducible ((r.comp i).comp j) := irreducibleFromEquiv e'
  exact irreducibleFromRestriction (r.comp i) j

local notation "K₀" => GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
    (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
    (reflects : FrobeniusReflectsLisse (fourthCoefficientField ℓ))
    (coherence : PointSectionPullbackCoherence (fourthCoefficientField ℓ))
    (lisse : IsLisseOfRank (katzOriginalAirySheaf (k := GeometricConstants) n ℓ) (D n))
    (changeBase : WittCompactBaseChange ℓ) (scale : WittCompactScaleInvariance ℓ)
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
local notation "T" => fourthCoefficientField ℓ
local notation "Ebar" => AlgebraicClosure (fourthCoefficientField ℓ)
local notation "lisseD" => katzDescendedOpen_lisse n ℓ std reflects lisse changeBase scale
local notation "desc" => realizedDescendedAction n C ℓ std lisseD coherence
local notation "rankD" => descendedAmbientRank n C ℓ std lisseD
local notation "orig" => katzOriginalAffinePowerStalks n ℓ std lisse (closureKummerAffinePoint n C K)
local notation "Dgm" => closureKummerRigidityDiagram n C K subgroup
local notation "deck" => closureKummerDeck n C K
local notation "iInf" => closureInertiaMap n C

include K subgroup invariance in
theorem pointedDescendedInertiaIrreducible (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (valued : CompleteValuationTheory) (extend : ChartInertia.IsometricAutomorphismExtension)
    (swan : WittAirySwan) (κ : K₀ˣ) : Representation.IsIrreducible
      ((pointedExtendedAction n C ℓ std reflects coherence lisse changeBase scale κ).comp iInf) := by
  letI : ∀ u, FiniteDimensional T (descendedChartModule n C ℓ u) := fun u =>
    Module.Finite.of_basis (descendedAmbientBasis n C ℓ std lisseD u)
  letI : Nonempty (Fin (D n)) := ⟨⟨0, Nat.mul_pos (h_pos n) (Nat.sub_pos_of_lt (q_gt_one n))⟩⟩
  obtain ⟨γ,⟨iso⟩⟩ := normalizedKummerFourierIso_actualMaps K₀ n ℓ κ changeBase scale
  have cmp := realizedKummerStalkFunctoriality n C ℓ std lisseD coherence K lisse subgroup invariance κ γ iso
  have irr := closureOriginalInertiaIrreducible n C K ℓ subgroup invariance std lisse hn hℓ valued extend swan γ
  exact irreducibleAcrossKummer deck Dgm iInf (closureAffinePowerEquiv n C K invariance γ).toMonoidHom
    (closureExtendedAction n C ℓ desc rankD κ) (closureOriginalAffineRepresentation n C K ℓ orig γ) cmp irr

end Suzuki.GrossMonodromy
