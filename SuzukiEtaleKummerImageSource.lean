/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiEtaleFourierComparisonSource
import SuzukiKatzAffinePlaneEndpoint

/-! Carry the primitive Kummer isomorphism to the original affine
representation. The local chart argument enters only through its inertia
kernel containment. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Katz Katz.WittAiry Module
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 4500
local notation "kbar" => GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
  (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
  (coherence : PointSectionPullbackCoherence (fourthCoefficientField ℓ))
local notation "T" => fourthCoefficientField ℓ
local notation "E" => AlgebraicClosure T

/-- The local chart theorem after choosing the common valued closure. -/
def NativeChartKernel (transport : InertiaPoint.GeometricPointTransport) : Prop :=
  ∀ (κ : kbarˣ) (desc : closedDescendedAction n C κ ℓ),
    finrank T (descendedChartModule n C ℓ κ) = D n →
    (closureStalkRepresentation n C κ ℓ transport).IsIrreducible →
    (chartBorelOverGross n κ C.Ω C.value (closure_chart_embedding n C κ)).ker ≤
      ((closedNormalizedAction n C κ ℓ desc).action.comp (closureInertiaMap n C)).ker

include coherence in
theorem affineImageFromEtaleChart (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (transport : InertiaPoint.GeometricPointTransport)
    (extend : ChartInertia.IsometricAutomorphismExtension) (valued : CompleteValuationTheory)
    (kernel : NativeChartKernel n C ℓ transport)
    (ramification : LaurentKummerRamification) (table : BorelDegreeBound n E)
    (exceptional : ExceptionalCharacters n E)
    (rank : WittAiryRank) (swan : WittAirySwan) (rigidity : WittAiryPhysicalRigidity)
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
    (normal : NormalOpenFundamentalSurjectivity) (inertia : AffineBoundaryInertiaGeneration) :
    let lisse := suzukiWittAiry_lisse (k := kbar) n ℓ hn hℓ rank
    let native := katzOriginalAffinePowerStalks n ℓ std lisse (closureKummerAffinePoint n C K)
    ∃ γ : kbarˣ, let H := (closureOriginalAffineRepresentation n C K ℓ native γ).toHomUnits.range
      geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) := by
  let lisse := suzukiWittAiry_lisse (k := kbar) n ℓ hn hℓ rank
  let lisseD := descendedOpenLisseFromEtale kbar n ℓ std lisse
  let desc := realizedDescendedAction n C ℓ std lisseD coherence
  let rankD := descendedAmbientRank n C ℓ std lisseD
  letI : ∀ κ, FiniteDimensional T (descendedChartModule n C ℓ κ) := fun κ =>
    Module.Finite.of_basis (descendedAmbientBasis n C ℓ std lisseD κ)
  let native := katzOriginalAffinePowerStalks n ℓ std lisse (closureKummerAffinePoint n C K)
  let Dgm := closureKummerRigidityDiagram n C K subgroup
  let deck := closureKummerDeck n C K
  let iInf := closureInertiaMap n C
  let iZero := closureTameInertia n C K
  let ext := closureExtendedAction n C ℓ desc rankD
  let orig := closureOriginalAffineRepresentation n C K ℓ native
  let powers := closureAffinePowerEquiv n C K invariance
  have orbits := GrossPlane.closureCompleteFibreOrbits n C valued extend
  let P := GrossPlane.explicitPublishedSuzukiCover n hn C.value (orbits _)
  obtain ⟨κ, compare⟩ := closureNormalizedImage n C P K ℓ hn valued (orbits _) ramification table exceptional
  obtain ⟨γ,⟨norm⟩⟩ := normalizedKummerFourierIsoFromEtale kbar n ℓ κ
  have stalks := realizedKummerStalkFunctoriality n C ℓ std lisseD coherence K lisse subgroup invariance
  obtain ⟨comp⟩ := stalks κ γ norm
  have fills := closureGrossFilling_of_affineInertia n C K P subgroup normal inertia valued extend
  have rigid := closureOriginalOnePunctureRigidity_of_source n C K ℓ P subgroup invariance std lisse hn hℓ
    valued extend normal rigidity
  let ri := closureRigidityInputFromOriginal n C K ℓ P desc rankD subgroup invariance native stalks fills rigid κ
  letI := closure_extends_laurent n C
  have tame := suzukiKummerBranchInputs (k := kbar) C.value C.dense n K.path K.action K.point K.regular
    ramification P.Y P.action P.p P.regular (P.tame K.path)
  obtain ⟨onKer⟩ := equivOnCoverKernel deck Dgm.identify Dgm.cover Dgm.fill Dgm.overCover (ext κ)
    ((orig γ).comp (powers γ).toMonoidHom) ⟨comp⟩
  have physical := airyPhysicalRigidity_of_affine deck iZero iInf Dgm.fillKernel (ext κ)
    (closureGrossQuotient n C P) (ri.affine γ) ri.fills tame.1
    (equivOnCoverKernel deck Dgm.identify Dgm.cover Dgm.fill Dgm.overCover (ext κ)
      (ri.affine γ) (ri.monodromy γ norm)) (ri.original γ)
  let up := kummerInertia deck iInf
  let sub := (deck.comp iInf).ker.subtype
  letI : Nonempty (Fin (D n)) := ⟨⟨0, Nat.mul_pos (h_pos n) (Nat.sub_pos_of_lt (q_gt_one n))⟩⟩
  letI := closureOriginalInertiaIrreducible n C K ℓ subgroup invariance std lisse hn hℓ valued extend swan γ
  let onInertia : Representation.Equiv (((ext κ).comp iInf).comp sub)
      ((orig γ).comp ((powers γ).toMonoidHom.comp (Dgm.fillKernel.comp up))) :=
    Representation.Equiv.mk onKer.toLinearEquiv (fun a => onKer.toIntertwiningMap.isIntertwining' (up a))
  letI : Representation.IsIrreducible (((ext κ).comp iInf).comp sub) := irreducibleFromEquiv onInertia
  have absIrred := irreducibleFromRestriction ((ext κ).comp iInf) sub
  have finiteIrred := closureStalkIrreducible_of_absolute n C κ ℓ (desc κ) (rankD κ) transport absIrred
  have image := compare (desc κ) (rankD κ) absIrred (kernel κ (desc κ) (rankD κ) finiteIrred) physical
  have extImage := (suzukiScalarExtension_image n _ (rankD κ)).mp image
  have ran : Dgm.cover.range = deck.ker := by
    rw [← Dgm.overCover]
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact (Dgm.identify a).property
    · intro hx
      exact ⟨Dgm.identify.symm ⟨x,hx⟩, congrArg Subtype.val (Dgm.identify.apply_symm_apply _)⟩
  have ontoFill := inverseKummerFundamental_onto kbar normal K.point.val
  obtain ⟨iso⟩ := affineImage_from_kummer hn deck Dgm.cover ran ((powers γ).toMonoidHom.comp Dgm.fill)
    ((powers γ).surjective.comp ontoFill) (ext κ) (orig γ) comp extImage
  letI := Finite.of_injective _ iso.injective
  exact ⟨γ,finite_geometricMatrixPoints _ _,⟨iso⟩⟩

end Suzuki.GrossMonodromy
