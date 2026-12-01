/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOriginalAffinePowerStalks
import SuzukiKatzPhysicalRigidity
import SuzukiKummerOriginalRigidityInputs

/-! The Suzuki geometric monodromy with physical rigidity on the
original affine Fourier sheaf. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Module
set_option autoImplicit false

local notation "kbar" => GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
  (K : ClosureKummerMark n C) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Ebar" => AlgebraicClosure (fourthCoefficientField ℓ)
local notation "Wbar" => W n Ebar

abbrev closureOriginalAffineStalks :=
  OriginalAffinePowerStalks n ℓ (closureKummerAffinePoint n C K)

abbrev closureOriginalAffineGroup (γ : kbarˣ) :=
  FiniteEtaleFundamentalGroup (closureKummerAffinePoint n C K ≫ affineKummerOriginalMap kbar n γ)

def closureAffinePowerEquiv (invariance : FrobeniusFactorEtaleInvariance) (γ : kbarˣ) :
    FiniteEtaleFundamentalGroup (closureKummerAffinePoint n C K) ≃*
      closureOriginalAffineGroup n C K γ :=
  affineKummerFundamentalGroupEquiv kbar n γ (closureKummerAffinePoint n C K) invariance

def closureOriginalAffineRepresentation (original : closureOriginalAffineStalks n C K ℓ) (γ : kbarˣ) :
    Representation Ebar (closureOriginalAffineGroup n C K γ) Wbar :=
  originalAffineAiryScalarAction n ℓ _ (original.atPoint γ) (original.rankAt γ)

variable (P : PublishedSuzukiCover n C.value)
  (desc : ∀ κ, closedDescendedAction n C κ ℓ)
  [fd : ∀ κ, FiniteDimensional (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ)]
  (rankD : ∀ κ, finrank (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ) = D n)
  (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
  (original : closureOriginalAffineStalks n C K ℓ)
local notation "Dgm" => closureKummerRigidityDiagram n C K subgroup
local notation "deck" => closureKummerDeck n C K
local notation "gross" => closureGrossQuotient n C P
local notation "iZero" => closureTameInertia n C K
local notation "iInf" => closureInertiaMap n C
local notation "power" => closureAffinePowerEquiv n C K invariance
local notation "orig" => closureOriginalAffineRepresentation n C K ℓ original
local notation "extended" => closureExtendedAction n C ℓ desc rankD
local notation "ΓT" => FiniteEtaleFundamentalGroup (closureWildPoint n C)
local notation "ΓK" => FiniteEtaleFundamentalGroup K.point.val
local notation "ΓA" => FiniteEtaleFundamentalGroup (closureKummerAffinePoint n C K)
local notation "ΓI" => ChartInertia.preserving (B := LaurentSeries kbar) C.value
local notation "Z" => Multiplicative (ZMod (e n))

/-- Standard lisse functoriality, in the chosen scalar bases. -/
abbrev closureOriginalStalkFunctoriality (κ : kbarˣ) : Prop :=
  @KummerOriginalStalkFunctoriality kbar _ _ ΓT ΓK ΓA Z _ _ _ _ (deck)
    (Dgm) Ebar Wbar Wbar _ _ _ _ _ (closureOriginalAffineGroup n C K)
    (fun _ => inferInstance) (power) (orig) n ℓ _ κ (extended κ)

/-- Katz's original affine physical rigidity at the original points,
tested against the finite Gross cover after filling. -/
abbrev closureOriginalOnePunctureRigidity : Prop :=
  @KummerOriginalPhysicalRigidity kbar _ ΓT ΓK ΓA Z ΓI _ _ _ _ _ (deck)
    (Dgm) Ebar Wbar _ _ _ (closureOriginalAffineGroup n C K)
    (fun _ => inferInstance) (power) (orig) n (gross) iInf

/-- The usual finite-cover inertia criterion for the marked Gross pullback. -/
abbrev closureGrossFilling : Prop :=
  ExtendsFiniteMonodromy (deck) iZero (Dgm).fillKernel ((gross).comp (deck).ker.subtype)

variable (stalks : ∀ κ, closureOriginalStalkFunctoriality n C K ℓ desc rankD subgroup
    invariance original κ)
  (fills : closureGrossFilling n C K P subgroup)
  (rigid : closureOriginalOnePunctureRigidity n C K ℓ P subgroup invariance original)

def closureRigidityInputFromOriginal (κ : kbarˣ) :
    closureKummerRigidityInput n C K ℓ P desc rankD subgroup κ :=
  @KummerRigidityInputs.ofOriginal kbar _ _ ΓT ΓK ΓA Z ΓI ΓI _ _ _ _ _ _ (deck)
    (Dgm) Ebar Wbar Wbar _ _ _ _ _ (closureOriginalAffineGroup n C K)
    (fun _ => inferInstance) (power) (orig) n ℓ _ κ (extended κ) (gross) iZero iInf
    (stalks κ) fills rigid

variable [NeZero (ℓ : kbar)] [Fintype (SuzukiField n)ˣ]
  (A : originalAffineAction n C ℓ)
  [FiniteDimensional (fourthCoefficientField ℓ) (originalAffineModule n C ℓ)]
  (rankA : finrank (fourthCoefficientField ℓ) (originalAffineModule n C ℓ) = D n)
  (inputs : FourierComparisonInputs ℓ)

include P K subgroup invariance original stalks fills rigid in
/-- Suzuki geometric image for Katz's original Airy sheaf, with the
original affine system specified at each Kummer-power point. -/
theorem katzOriginalSuzukiFromAffine (hn : 1 ≤ n) (hℓ : ℓ ≠ 2) (std : CompleteValuationTheory)
    (orbits : CompleteFibreInertiaOrbits (k := kbar) inverseGrossParameter C.value)
    (ramification : LaurentKummerRamification)
    (table : BorelDegreeBound n Ebar) (exceptional : ExceptionalCharacters n Ebar)
    (localIrred : ∀ κ, (closureStalkRepresentation n C κ ℓ inputs.transport).IsIrreducible)
    (absIrred : ∀ κ, Representation.IsIrreducible ((extended κ).comp iInf))
    (groups : ∀ κ, aknotDescentComparison n κ ℓ (closureWildPoint n C) (originalAffinePoint n C)
      (closureFourierPoint n C κ) rfl (closurePoint_over n C κ) A (desc κ) rankA (rankD κ))
    (changeBase : WittCompactBaseChange ℓ) (scale : WittCompactScaleInvariance ℓ) :
    let H := (suzukiScalarExtension n A.action rankA).toHomUnits.range
    geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) :=
  katzOriginalSuzuki n C K ℓ P desc rankD subgroup invariance
    (closureRigidityInputFromOriginal n C K ℓ P desc rankD subgroup invariance original stalks fills rigid)
    A rankA inputs hn hℓ std orbits ramification table exceptional localIrred absIrred groups changeBase scale

/-- Restrict the affine Airy action on this very stalk along the dense open. -/
def restrictOriginalAiry (B : OriginalAffineAiryAction n ℓ (originalAffinePoint n C)) :
    originalAffineAction n C ℓ where
  action := B.action.comp (finiteEtaleBaseChangeFundamentalGroupMap
    (affineInclusion kbar) (closureWildPoint n C))
  geometricPoint g s hs hg t ht he := by
    subst g
    let j := affineInclusion kbar
    let x := closureWildPoint n C
    have hs' : s.hom ≫ (x ≫ j) = x ≫ j :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) hs)
    exact B.geometricPoint _ s hs'
      (finiteEtaleBaseChangeFundamentalGroupMap_precompose j x s hs) t ht he

include P K subgroup invariance original stalks fills rigid in
/-- Image of the original affine fundamental group itself. The surjectivity
input is the dense-open theorem for the normal affine line (Stacks 0BQI). -/
theorem katzOriginalSuzukiGeometricMonodromy
    (B : OriginalAffineAiryAction n ℓ (originalAffinePoint n C))
    (onto : Function.Surjective (finiteEtaleBaseChangeFundamentalGroupMap
      (affineInclusion kbar) (closureWildPoint n C)))
    (hn : 1 ≤ n) (hℓ : ℓ ≠ 2) (std : CompleteValuationTheory)
    (orbits : CompleteFibreInertiaOrbits (k := kbar) inverseGrossParameter C.value)
    (ramification : LaurentKummerRamification)
    (table : BorelDegreeBound n Ebar) (exceptional : ExceptionalCharacters n Ebar)
    (localIrred : ∀ κ, (closureStalkRepresentation n C κ ℓ inputs.transport).IsIrreducible)
    (absIrred : ∀ κ, Representation.IsIrreducible ((extended κ).comp iInf))
    (groups : ∀ κ, aknotDescentComparison n κ ℓ (closureWildPoint n C) (originalAffinePoint n C)
      (closureFourierPoint n C κ) rfl (closurePoint_over n C κ)
      (restrictOriginalAiry n C ℓ B) (desc κ) rankA (rankD κ))
    (changeBase : WittCompactBaseChange ℓ) (scale : WittCompactScaleInvariance ℓ) :
    let H := (suzukiScalarExtension n B.action rankA).toHomUnits.range
    geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) := by
  let f := finiteEtaleBaseChangeFundamentalGroupMap (affineInclusion kbar) (closureWildPoint n C)
  have images : (suzukiScalarExtension n (restrictOriginalAiry n C ℓ B).action rankA).toHomUnits.range =
      (suzukiScalarExtension n B.action rankA).toHomUnits.range := by
    apply SetLike.ext'
    change Set.range (fun g => (suzukiScalarExtension n B.action rankA).toHomUnits (f g)) =
      Set.range (suzukiScalarExtension n B.action rankA).toHomUnits
    ext v
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨f g, rfl⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨g, rfl⟩ := onto a
      exact ⟨g, rfl⟩
  have h := katzOriginalSuzukiFromAffine n C K ℓ P desc rankD subgroup invariance original
    stalks fills rigid (restrictOriginalAiry n C ℓ B) rankA inputs hn hℓ std orbits
    ramification table exceptional localIrred absIrred groups changeBase scale
  obtain ⟨closedImage, ⟨iso⟩⟩ := h
  exact ⟨by simpa only [images] using closedImage,
    ⟨(MulEquiv.subgroupCongr images.symm).trans iso⟩⟩

end Suzuki.GrossMonodromy
