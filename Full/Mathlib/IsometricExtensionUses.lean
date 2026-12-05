/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.Mathlib.IsometricExtension
import Full.Mathlib.FiniteHenselian

/-!
# The library's applications of `IsometricAutomorphismExtension`, without it

`IsometricAutomorphismExtension` is *applied* at exactly two places in the library; every other
occurrence only passes the hypothesis on to these two:

* `Suzuki.ChartInertia.borel_surjective` (SuzukiBorelQuotient.lean:65) — replaced by
  `Suzuki.ChartInertia.borel_surjective_free`;
* `Suzuki.GrossMonodromy.closureAlgebraicCore_lift` (SuzukiCompletedRigiditySource.lean:27) —
  replaced by `Suzuki.GrossMonodromy.closureAlgebraicCore_lift_free` (which also drops
  `std : CompleteValuationTheory`).

The completeness of the second extension for `originalSuzukiSecondRealValuation` (needed for the
narrowed statement) is `Suzuki.ChartInertia.secondExtension_completeSpace`.
-/

noncomputable section

open Ladic
open scoped NNReal WithZero

namespace LaurentComp

/-- Transported completeness: a finite extension of a field isomorphic to `k((t))` is complete for
any extension of a valuation equivalent to the transported Laurent valuation. -/
theorem completeSpace_of_laurentEquiv (k K L : Type) [Field k] [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (e : K ≃+* LaurentSeries k)
    (w : Valuation K ℝ≥0) (hw : w.IsEquiv (Valued.v.comap e.toRingHom))
    (v : Valuation L ℝ≥0) (h : ∀ x, v (algebraMap K L x) = w x) :
    CompleteSpace (WithAbs (valuationRealAbsoluteValue v)) := by
  letI : Algebra (LaurentSeries k) L := ((algebraMap K L).comp e.symm.toRingHom).toAlgebra
  letI : Algebra (LaurentSeries k) K := e.symm.toRingHom.toAlgebra
  haveI : IsScalarTower (LaurentSeries k) K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional (LaurentSeries k) K :=
    Module.Finite.of_surjective (Algebra.linearMap (LaurentSeries k) K)
      (fun y => ⟨e y, by
        rw [Algebra.linearMap_apply, RingHom.algebraMap_toAlgebra]
        exact e.symm_apply_apply y⟩)
  haveI : FiniteDimensional (LaurentSeries k) L := Module.Finite.trans K L
  let w' : Valuation (LaurentSeries k) ℝ≥0 := w.comap e.symm.toRingHom
  have hw' : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsEquiv w' := by
    intro x y
    have := hw (e.symm x) (e.symm y)
    simp only [Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply] at this
    exact this.symm
  have hc := completeSpace_of_finite L w' hw' v (fun x => h (e.symm x))
  have heq : CompletedAlgClosure.absVal v = valuationRealAbsoluteValue v :=
    AbsoluteValue.ext (fun _ => rfl)
  exact heq ▸ hc

end LaurentComp

namespace Suzuki.ChartInertia

local notation "kbar" => GeometricConstants

/-- The second extension is complete for its real valuation. -/
theorem secondExtension_completeSpace (n : ℕ) :
    CompleteSpace (WithAbs (valuationRealAbsoluteValue (originalSuzukiSecondRealValuation n))) := by
  have hequiv : (GrossMonodromy.markedBaseValue n).IsEquiv
      (Valued.v.comap (GrossMonodromy.chartBaseInGross n 1).toRingEquiv.toRingHom) := by
    intro x y
    exact (GrossMonodromy.markedBaseValue_equiv n x y).trans (by
      change _ ↔ Valued.v (GrossMonodromy.chartBaseInGross n 1 x) ≤
        Valued.v (GrossMonodromy.chartBaseInGross n 1 y)
      rw [GrossMonodromy.scaledBase_discrete, GrossMonodromy.scaledBase_discrete])
  exact LaurentComp.completeSpace_of_laurentEquiv kbar (InertiaPoint.Base n)
    (SecondExtension kbar n) (GrossMonodromy.chartBaseInGross n 1).toRingEquiv
    (GrossMonodromy.markedBaseValue n) hequiv (originalSuzukiSecondRealValuation n) (fun _ => rfl)

theorem secondExtension_nontrivial (n : ℕ) : (originalSuzukiSecondRealValuation n).IsNontrivial := by
  obtain ⟨x, h0, h1⟩ := (GrossMonodromy.grossBaseValue_nontrivial n).exists_val_nontrivial
  exact ⟨⟨_, h0, h1⟩⟩

variable (n : ℕ) {Ω : Type} [Field Ω]
  [Algebra (TameBaseField GeometricConstants n (geometricFiniteEmbedding n)) Ω]
  [Algebra (SecondExtension GeometricConstants n) Ω]
  [IsScalarTower (TameBaseField GeometricConstants n (geometricFiniteEmbedding n))
    (SecondExtension GeometricConstants n) Ω]
  (v : Valuation Ω NNReal)

/-- `borel_surjective` without `IsometricAutomorphismExtension`. -/
theorem borel_surjective_free [IsAlgClosed Ω] [v.IsNontrivial]
    [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
    (extendsValue : ∀ x, v (algebraMap (SecondExtension GeometricConstants n) Ω x) =
      originalSuzukiSecondRealValuation n x)
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue v) |
      IsAlgebraic (SecondExtension GeometricConstants n) x.ofAbs}) :
    Function.Surjective (borel n v) := by
  have hc : v.comap (algebraMap (SecondExtension GeometricConstants n) Ω) =
      originalSuzukiSecondRealValuation n := Valuation.ext extendsValue
  haveI : (v.comap (algebraMap (SecondExtension GeometricConstants n) Ω)).IsNontrivial :=
    hc ▸ secondExtension_nontrivial n
  haveI : CompleteSpace (WithAbs (valuationRealAbsoluteValue
      (v.comap (algebraMap (SecondExtension GeometricConstants n) Ω)))) :=
    hc ▸ secondExtension_completeSpace n
  apply (geometricSecondBorelGaloisEquiv n).symm.surjective.comp
  intro σ
  obtain ⟨τ, isometry, above⟩ := ChartIso.isometricExtension_complete
    (M := SecondExtension GeometricConstants n) v dense σ.toRingEquiv
    (fun x => (extendsValue _).trans ((finite_isometric n σ x).trans (extendsValue _).symm))
  let lift : Ω ≃ₐ[(TameBaseField GeometricConstants n (geometricFiniteEmbedding n))] Ω :=
    { τ with
      commutes' := fun x => by
        rw [IsScalarTower.algebraMap_apply (TameBaseField GeometricConstants n
          (geometricFiniteEmbedding n)) (SecondExtension GeometricConstants n) Ω]
        exact (above _).trans (congrArg (algebraMap (SecondExtension GeometricConstants n) Ω)
          (σ.commutes x)) }
  refine ⟨⟨lift, isometry⟩, ?_⟩
  apply AlgEquiv.ext
  intro x
  apply (algebraMap (SecondExtension GeometricConstants n) Ω).injective
  exact (lift.restrictNormal_commutes (SecondExtension GeometricConstants n) x).trans (above x)

end Suzuki.ChartInertia

namespace Suzuki.GrossMonodromy

local notation "F" => LaurentSeries GeometricConstants

/-- `closureAlgebraicCore_lift` without `IsometricAutomorphismExtension` or
`CompleteValuationTheory`. -/
theorem closureAlgebraicCore_lift_free (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
    (s : closureAlgebraicCore n C ≃ₐ[F] closureAlgebraicCore n C) :
    ∃ t : ChartInertia.preserving (B := F) C.value,
      ∀ a : closureAlgebraicCore n C, t.val (a : C.Ω) = (s a : C.Ω) := by
  let A := closureAlgebraicCore n C
  let i : A →+* C.Ω := algebraMap A C.Ω
  have eqv : C.value.comap (i.comp s.toRingHom) = C.value.comap i := by
    apply LaurentComp.laurent_unique A (grossBaseValue n) (grossBaseValue_equiv n).symm
    · intro x
      change C.value (i (s (algebraMap F A x))) = _
      rw [s.commutes]
      exact C.restrictValue x
    · exact C.restrictValue
  have hdr : DenseRange (fun a : A => WithAbs.toAbs (valuationRealAbsoluteValue C.value) (i a)) := by
    refine C.dense.mono ?_
    intro x hx
    exact ⟨⟨x.ofAbs, mem_algebraicClosure_iff.mpr hx⟩, rfl⟩
  obtain ⟨t, ht, hts⟩ := ChartIso.extend_of_dense C.value i hdr s.toRingEquiv
    (fun a => congrArg (fun v : Valuation A NNReal => v a) eqv)
  let u : C.Ω ≃ₐ[F] C.Ω :=
    { t with
      commutes' := fun x => (hts (algebraMap F A x)).trans (congrArg i (s.commutes x)) }
  exact ⟨⟨u, ht⟩, hts⟩

end Suzuki.GrossMonodromy

#print axioms LaurentComp.completeSpace_of_laurentEquiv
#print axioms Suzuki.ChartInertia.secondExtension_completeSpace
#print axioms Suzuki.ChartInertia.borel_surjective_free
#print axioms Suzuki.GrossMonodromy.closureAlgebraicCore_lift_free
