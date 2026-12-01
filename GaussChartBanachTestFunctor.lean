/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachTopologicalDomain

/-! The isomorphism of test-point functors for a closed rational disc.
It commutes with all continuous morphisms of complete affinoid test
pairs over the ground field, including maps to nonreduced algebras. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial Topology ValuationSpectrum
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000

variable {L k A D : Type} [Field L] [Field k] [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Finite k[X] D] {v : Valuation L NNReal} {c : k →+* L} {unit : ∀ s : k, s ≠ 0 → v (c s) = 1}
    {a : L} {r : Lˣ} (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "S" => unitGaussCompletion v
local notation "T" => finitePullback v a r A
local notation "chart" => canonicalChartModel v c a r A D unit red model
local notation "base" => (algebraMap L[X] A).comp (C : L →+* L[X])
local notation "z" => algebraMap L[X] A (discVariable a r)

section Tests
variable {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E] [IsHuberRing E]
    [T0Space E] [CompleteSpace E] (u : L →+* E)
    (cont : Continuous (fun b : WithAbs (valuationRealAbsoluteValue v) => u b.ofAbs))
    (P : Subring E) (plus : IsRingOfIntegralElements P) (ground : ∀ b : v.valuationSubring, u b.val ∈ P)

abbrev chartPairTestHom :=
  {f : T →+* E // chartRingHomContinuous red model π nz small f ∧ Set.MapsTo f (chartPlus red model) P ∧
    (f.comp (chart).restrict).comp base = u}

abbrev affineDiscTestHom (a : L) (r : Lˣ) :=
  {e : A →+* E // e.comp base = u ∧ e (algebraMap L[X] A (discVariable a r)) ∈ P}

def chartPairTestRestriction (f : chartPairTestHom red model π nz small u P) :
    affineDiscTestHom (A := A) u P a r :=
  ⟨f.val.comp (chart).restrict,f.property.2.2,f.property.2.1 (chartPlus_normalizedVariable red model)⟩

include cont plus ground in
def chartPairTestEquiv : chartPairTestHom red model π nz small u P ≃ affineDiscTestHom (A := A) u P a r := by
  apply Equiv.ofBijective (chartPairTestRestriction red model π nz small u P)
  constructor
  · intro f g same
    exact Subtype.ext (chart_lifts_unique red model π nz small f.property.1 g.property.1 (congrArg Subtype.val same))
  · intro e
    obtain ⟨f,⟨cf,integers,res⟩,_⟩ := (chart_completeHuberPair_universal red model π nz small u cont P plus ground e.val e.property.1).mpr e.property.2
    exact ⟨⟨f,cf,integers,(congrArg (fun h : A →+* E => h.comp base) res).trans e.property.1⟩,Subtype.ext res⟩

variable {F : Type} [CommRing F] [UniformSpace F] [IsUniformAddGroup F] [IsHuberRing F] [T0Space F] [CompleteSpace F]
    (u' : L →+* F) (Q : Subring F) (f : E →+* F) (hf : Continuous f) (integral : Set.MapsTo f P Q) (over : f.comp u = u')

def chartTestPostcomp (x : chartPairTestHom red model π nz small u P) : chartPairTestHom red model π nz small u' Q := by
  refine ⟨f.comp x.val,?_,integral.comp x.property.2.1,?_⟩
  · letI := (chart).generic.toAlgebra
    letI := canonicalChart_generic_localization red model π nz small
    letI := Katz.FormalSpecialization.tateTopology (chartUniformizer v c unit D π small) T
    exact hf.comp x.property.1
  · exact (congrArg f.comp x.property.2.2).trans over

def affineDiscTestPostcomp (x : affineDiscTestHom (A := A) u P a r) : affineDiscTestHom (A := A) u' Q a r :=
  ⟨f.comp x.val,(congrArg f.comp x.property.1).trans over,integral x.property.2⟩

variable (cont' : Continuous (fun b : WithAbs (valuationRealAbsoluteValue v) => u' b.ofAbs))
    (plus' : IsRingOfIntegralElements Q) (ground' : ∀ b : v.valuationSubring, u' b.val ∈ Q)

theorem chartPairTestEquiv_natural (x : chartPairTestHom red model π nz small u P) :
    chartPairTestEquiv red model π nz small u' cont' Q plus' ground'
      (chartTestPostcomp red model π nz small u P u' Q f hf integral over x) =
    affineDiscTestPostcomp u P u' Q f integral over (chartPairTestEquiv red model π nz small u cont P plus ground x) := rfl

end Tests
end Katz.GaussChartSpecialization
