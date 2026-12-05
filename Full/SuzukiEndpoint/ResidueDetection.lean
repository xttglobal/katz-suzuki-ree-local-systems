/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOuterResidueCompactification
import ReeGaussianResidueLevels
import ReeFiniteHOneTorsors
import ReeAlgebraicChartInjection
import Ladic.SchemeCurveExtension
import Mathlib.RingTheory.Unramified.Dedekind

/-! # Finite H¹ of the Suzuki residue curves is detected on their affine charts

Each proper residue curve is the glued quadratic Artin–Schreier curve, an
integral proper curve whose local rings are valuation rings. A finite étale
torsor which has a section over a nonempty open subscheme therefore has a
section everywhere (valuative criterion, `Ladic.proper_genericMap_extends_unique`).
With the torsor interpretation of finite H¹ (`FiniteHOneTorsorRepresentation`)
this gives injectivity of restriction from the proper residue curves to the
product of their affine charts, the Suzuki analogue of
`Ree.RationalEquationField.signedResidueAlgebraicCharts_joint`. -/
noncomputable section
namespace Suzuki.SuzukiEndpoint
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Ladic
open Katz.FiniteCoefficients Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem isSeparated_of_hom {X Y : Scheme.{0}} (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] :
    X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

/-- On an integral separated scheme whose local rings are valuation rings, a
finite-coefficient class of degree one vanishing on a nonempty open
subscheme vanishes. -/
theorem finiteHOne_eq_zero_of_open {ℓ : ℕ} [Fact ℓ.Prime] (torsors : FiniteHOneTorsorRepresentation ℓ)
    {X V : Scheme.{0}} [IsIntegral X] [X.IsSeparated]
    (hval : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (v : V ⟶ X) [IsOpenImmersion v] [Nonempty V] (r : ℕ) (x : ellAdicFiniteHOne X ℓ r)
    (hx : ellAdicFiniteCohomologyPullback v ℓ r 1 x = 0) : x = 0 := by
  obtain ⟨Q, q, hfin, _, hzero, hpull⟩ := torsors X r x
  obtain ⟨s, hs⟩ := (hpull V v).mp hx
  letI := hfin
  letI : Q.IsSeparated := isSeparated_of_hom q
  have hopen : IsOpen (Set.range v) := v.isOpenEmbedding.isOpen_range
  have hgen : genericPoint X ∈ Set.range v :=
    ((genericPoint_spec X).mem_open_set_iff hopen).mpr (by simpa using Set.range_nonempty v)
  have hrange : Set.range (X.fromSpecStalk (genericPoint X)) ⊆ Set.range v := by
    rw [Scheme.range_fromSpecStalk]
    intro y hy
    exact hopen.stableUnderGeneralization hy hgen
  let lift := IsOpenImmersion.lift v (X.fromSpecStalk (genericPoint X)) hrange
  have hlift : lift ≫ v = X.fromSpecStalk (genericPoint X) := IsOpenImmersion.lift_fac _ _ _
  have hf : (lift ≫ s) ≫ q = X.fromSpecStalk (genericPoint X) ≫ 𝟙 X := by
    rw [Category.assoc, hs, hlift, Category.comp_id]
  obtain ⟨g, ⟨_, hg⟩, _⟩ := proper_genericMap_extends_unique (𝟙 X) q hval (lift ≫ s) hf
  exact hzero.mpr ⟨g, hg⟩

section Quadratic

variable {K : Type} [Field K] [CharP K 2]

private def affineOpenStalkEquiv (R : CommRingCat) {X : Scheme}
    (f : Spec R ⟶ X) [IsOpenImmersion f] (p : PrimeSpectrum R) :
    X.presheaf.stalk (f p) ≃+* Localization.AtPrime p.asIdeal :=
  ((asIso (f.stalkMap p)) ≪≫ Spec.stalkIso R p).commRingCatIsoToRingEquiv

private theorem affineOpenStalk_valuation (R : CommRingCat) [IsDedekindDomain R]
    {X : Scheme} (f : Spec R ⟶ X) [IsOpenImmersion f] (p : PrimeSpectrum R)
    [IsDomain (X.presheaf.stalk (f p))] :
    ValuationRing (X.presheaf.stalk (f p)) := by
  let e := affineOpenStalkEquiv R f p
  letI : ValuationRing (Localization.AtPrime p.asIdeal) := by
    by_cases hp : p.asIdeal = ⊥
    · letI : Field (Localization.AtPrime p.asIdeal) := IsField.toField <| by
        simp [IsLocalRing.isField_iff_maximalIdeal_eq,
          ← Localization.AtPrime.map_eq_maximalIdeal, hp]
      infer_instance
    · letI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
        R hp (Localization.AtPrime p.asIdeal)
      infer_instance
  exact Function.Surjective.valuationRing e.symm.toRingHom e.symm.surjective

theorem quadraticASAlgebra_isDedekindDomain (n : ℕ) :
    IsDedekindDomain (ASAlgebra (quadraticASPolynomial (K := K) n)) := by
  letI := quadraticASAlgebra_isDomain (K := K) n
  exact isDedekindDomain.of_formallyUnramified K[X] _

instance quadraticGluedCurve_isIntegral (n : ℕ) : IsIntegral (quadraticGluedCurve (K := K) n) :=
  quadraticGluedCurve_integral (K := K) n

theorem quadraticGluedCurve_stalk_valuationRing (n : ℕ) (x : quadraticGluedCurve (K := K) n) :
    ValuationRing ((quadraticGluedCurve (K := K) n).presheaf.stalk x) := by
  by_cases hx : x ∈ Set.range (quadraticGluedAffineInclusion (K := K) n)
  · obtain ⟨p, rfl⟩ := hx
    letI := quadraticASAlgebra_isDedekindDomain (K := K) n
    exact @affineOpenStalk_valuation (.of (ASAlgebra (quadraticASPolynomial (K := K) n)))
      (inferInstanceAs (IsDedekindDomain (ASAlgebra (quadraticASPolynomial (K := K) n))))
      (quadraticGluedCurve (K := K) n) (quadraticGluedAffineInclusion (K := K) n) inferInstance p
      inferInstance
  · rw [quadraticGluedCurve_eq_infinity_of_not_affine (K := K) n x hx]
    infer_instance

omit [CharP K 2] in
theorem quadraticGluedCurve_isSeparated (n : ℕ) : (quadraticGluedCurve (K := K) n).IsSeparated := by
  letI := quadraticGluedCurveStructureMap_isProper (K := K) n
  exact isSeparated_of_hom (quadraticGluedCurveStructureMap (K := K) n)

end Quadratic

section Residue

variable (n : ℕ) [Fintype (SuzukiField n)ˣ] (ℓ : ℕ) [Fact ℓ.Prime]
local notation "C₀" => quadraticGluedCurve (K := GeometricConstants) n
local notation "P₀" => outerResidueCompactification n
local notation "j₀" => outerResidueOpen n

/-- Restriction from the proper residue curves to the product of their
affine charts is injective on finite H¹. -/
theorem outerResidueOpen_finiteHOne_injective (torsors : FiniteHOneTorsorRepresentation ℓ) (r : ℕ) :
    Function.Injective (ellAdicFiniteCohomologyPullback j₀ ℓ r 1) := by
  intro a b hab
  apply sub_eq_zero.mp
  let x := a - b
  have hx : ellAdicFiniteCohomologyPullback j₀ ℓ r 1 x = 0 :=
    (map_sub _ a b).trans (sub_eq_zero.mpr hab)
  let P := fun _ : OuterResidueLabel n => C₀
  apply finiteCoproduct_joint_zero ℓ r P 1 x
  intro i
  let ι := Sigma.ι P i
  letI : IsOpenImmersion ι := by
    change IsOpenImmersion ((sigmaOpenCover P).f i)
    infer_instance
  let v := pullback.snd j₀ ι
  have hv : ellAdicFiniteCohomologyPullback v ℓ r 1 (ellAdicFiniteCohomologyPullback ι ℓ r 1 x) = 0 := by
    rw [← ellAdicFiniteHOnePullback_comp, ← pullback.condition, ellAdicFiniteHOnePullback_comp, hx,
      map_zero]
  letI : IsIntegral C₀ := quadraticGluedCurve_integral (K := GeometricConstants) n
  letI : (C₀).IsSeparated := quadraticGluedCurve_isSeparated (K := GeometricConstants) n
  -- the chart over component `i` is nonempty
  have hne : Nonempty ↥(pullback j₀ ι) := by
    obtain ⟨pt⟩ : Nonempty (quadraticASCurve (K := GeometricConstants) n) := by
      change Nonempty (PrimeSpectrum (ASAlgebra (quadraticASPolynomial (K := GeometricConstants) n)))
      infer_instance
    let p := quadraticGluedAffineInclusion (K := GeometricConstants) n pt
    have hp : p ∈ Set.range v := by
      rw [IsOpenImmersion.range_pullbackSnd j₀ ι]
      change ι p ∈ Set.range j₀
      by_contra hcon
      have hcompl : ι p ∈ (Set.range j₀)ᶜ := hcon
      rw [outerResidueOpen_affine_complement n] at hcompl
      obtain ⟨i', hi'⟩ := hcompl
      have := (sigmaι_eq_iff P i' i _ _).mp hi'
      have heq : quadraticGluedInfinityPoint (K := GeometricConstants) n = p := by
        obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp this
        subst h1
        exact eq_of_heq h2
      exact quadraticGluedInfinityPoint_not_mem_affine (K := GeometricConstants) n ⟨pt, heq.symm⟩
    obtain ⟨y, _⟩ := hp
    exact ⟨y⟩
  exact finiteHOne_eq_zero_of_open torsors
    (quadraticGluedCurve_stalk_valuationRing (K := GeometricConstants) n) v r _ hv

/-- The affine residue charts jointly detect finite H¹ of the proper residue
curves (Suzuki form of `signedResidueAlgebraicCharts_joint`). -/
theorem outerResidueCharts_joint (torsors : FiniteHOneTorsorRepresentation ℓ) (r : ℕ)
    (x : ellAdicFiniteHOne P₀ ℓ r)
    (zero : ∀ z, ellAdicFiniteCohomologyPullback (algebraicResidueInclusion j₀ z) ℓ r 1 x = 0) :
    x = 0 := by
  apply outerResidueOpen_finiteHOne_injective n ℓ torsors r
  rw [map_zero]
  apply finiteSpecProduct_joint_zero (fun z : OuterResidueLabel n => CommRingCat.of (OuterResidueAlgebra n z))
    ℓ r 1
  intro z
  exact (finiteOpen_comp_zero_iff
    (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun z => OuterResidueAlgebra n z) z))) j₀ ℓ r 1 x).mp
    (zero z)

end Residue

end Suzuki.SuzukiEndpoint
