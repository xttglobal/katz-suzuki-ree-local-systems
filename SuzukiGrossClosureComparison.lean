/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPublishedCover
import SuzukiGrossClosurePoint
import SuzukiGrossMonodromyApplication

/-! The global Gross comparison on the specific common valued field,
with all embeddings, completed branch and Kummer markings chosen. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Module
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false
local notation "kbar" => GeometricConstants
local notation "F" => LaurentSeries kbar

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
  (P : PublishedSuzukiCover n C.value)

abbrev closureWildPoint := wildPoint (k := kbar) (Ω := C.Ω)
abbrev closureTamePoint := tamePoint (k := kbar) (Ω := C.Ω)
abbrev closureInertiaMap := chartInertiaToGeometric (k := kbar) inverseGrossParameter
  (ChartInertia.preserving (B := F) C.value)
abbrev closureGrossQuotient := nativeGrossQuotient n inverseGrossParameter P.Y P.action P.p P.regular

structure MarkedCyclicTorsor {X : Scheme} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (t w : Spec (.of Ω) ⟶ X) (Y : FiniteEtaleOver X) (m : ℕ) where
  path : finiteEtaleGeometricFiber t ≅ finiteEtaleGeometricFiber w
  action : Multiplicative (ZMod m) →* Aut Y
  point : (finiteEtaleGeometricFiber w).obj Y
  regular : Function.Bijective (fun g : Multiplicative (ZMod m) =>
    (finiteEtaleGeometricFiber w).map (action g).hom point)

abbrev ClosureKummerMark := MarkedCyclicTorsor (closureTamePoint n C) (closureWildPoint n C)
  (kummerCover kbar n) (e n)

def chooseClosureKummerMark (paths : GeometricPointPaths) (powers : EtalePowerTorsors) :
    ClosureKummerMark n C := by
  have h := markedKummerData (k := kbar) (Ω := C.Ω) n paths powers
  exact ⟨h.1.some, h.2.choose, h.2.choose_spec.choose, h.2.choose_spec.choose_spec⟩

variable (K : ClosureKummerMark n C)
abbrev closureTameInertia := torusBranchMap (k := kbar) inverseGrossParameter⁻¹ C.value K.path
abbrev closureKummerDeck := nativeKummerQuotient n inverseGrossParameter K.action K.point K.regular

variable (ℓ : ℕ) [Fact ℓ.Prime]
abbrev descendedChartModule (κ : kbarˣ) := (pointSections (fourthCoefficientField ℓ)
  (closureFourierPoint n C κ)).obj (CoverInclusion.V (DescendedFibre.family (k := kbar) n) ℓ)

/-- Use the published marked plane and Kummer ramification on the Gross
torsor. The three representation hypotheses are local irreducibility,
the Fourier chart kernel, and affine physical rigidity. -/
theorem closureNormalizedImage (hn : 1 ≤ n) (std : CompleteValuationTheory)
    (orbits : CompleteFibreInertiaOrbits (k := kbar) inverseGrossParameter C.value)
    (ramification : LaurentKummerRamification)
    (table : BorelDegreeBound n (AlgebraicClosure (fourthCoefficientField ℓ)))
    (exceptional : ExceptionalCharacters n (AlgebraicClosure (fourthCoefficientField ℓ))) :
    ∃ κ : kbarˣ, ∀ (desc : closedDescendedAction n C κ ℓ)
      [FiniteDimensional (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ)]
      (rank : finrank (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ) = D n),
      let r := (closedNormalizedAction n C κ ℓ desc).action
      let ext := suzukiScalarExtension n r rank
      Representation.IsIrreducible (ext.comp (closureInertiaMap n C)) →
      (chartBorelOverGross n κ C.Ω C.value (closure_chart_embedding n C κ)).ker ≤
        (r.comp (closureInertiaMap n C)).ker →
      AiryPhysicalRigidity (n := n) (closureTameInertia n C K) (closureInertiaMap n C)
        (closureKummerDeck n C K) ext (closureGrossQuotient n C P) →
      Nonempty (r.toHomUnits.range ≃* G n) := by
  letI := closure_extends_laurent n C
  let LF := completedCoverFieldFactor (wildInverseCoordinate (k := kbar)) P.Y P.p
  have tame := suzukiKummerBranchInputs (k := kbar) C.value C.dense n K.path K.action K.point
    K.regular ramification P.Y P.action P.p P.regular (P.tame K.path)
  obtain ⟨κ, compare⟩ := normalizedNativeSuzukiImage n C.value P.Y P.action P.p P.regular LF hn
    (closure_henselian_range n C std LF.embedding) P.plane.coordinates orbits P.wild K.action K.point
    K.regular (closureTameInertia n C K) table exceptional tame.1 tame.2
  refine ⟨κ, ?_⟩
  intro desc fd rank r ext irred kernel rigid
  let a := closure_chart_embedding n C κ
  letI := embeddedChart_finite n C κ a
  exact compare a r rank (closure_henselian_subfield n C std (embeddedChartField n κ a)) irred kernel rigid

end Suzuki.GrossMonodromy
