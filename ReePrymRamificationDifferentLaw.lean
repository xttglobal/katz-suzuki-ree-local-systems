/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-! Hilbert's local different formula for a totally ramified Galois
place, in the uniformizer form of Serre, Local Fields, IV §1,
Proposition 4. The different is Mathlib's trace-dual ideal and the
valuation is that of the height-one prime. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open IsDedekindDomain Module
def TotallyRamifiedDifferentFormula : Prop := by
  classical
  exact ∀ {R S K L : Type} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Module.IsTorsionFree R S] [Module.Finite R S]
    [Field K] [Field L] [Algebra K L] [Algebra R K] [IsFractionRing R K] [Algebra R L]
    [IsScalarTower R K L] [Algebra S L] [IsFractionRing S L] [IsScalarTower R S L]
    [FiniteDimensional K L] [IsGalois K L] [Fintype (L ≃ₐ[K] L)] [DecidableEq (L ≃ₐ[K] L)]
    (p : HeightOneSpectrum R) (w : HeightOneSpectrum S),
    w.asIdeal.LiesOver p.asIdeal → p.asIdeal.ramificationIdx' w.asIdeal = finrank K L →
    p.asIdeal.inertiaDeg' w.asIdeal = 1 →
    ∀ π : L, (w.valuation L).IsUniformizer π →
      (multiplicity w.asIdeal (differentIdeal R S) : ℤ) =
        ∑ g ∈ (Finset.univ.erase (1 : L ≃ₐ[K] L)),
          -WithZero.log (w.valuation L (g π-π))
end Ree.DefiningField.PrymModel
