/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSignedSelectedStalk
import ReeSignedCubicLine
import ReeCoordinateScalarDescent

/-! Recover the full Borel action on the original signed Fourier stalk from
the transitions on its chosen chart models. -/
noncomputable section
namespace Ree.RationalEquationField
open Module Ladic AlgebraicGeometry CategoryTheory Ree.LaurentTower Ree.FourierGrossStalk
open GaussianCharacter Katz.GaussChartSpecialization
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem reflect_coe {T V : Type*} [Field T] [AddCommGroup V] [Module T V]
    (U : Submodule T V) (b : Bool) (x : U) :
    ((reflect b x : U) : V) = reflect b (x : V) := by cases b <;> rfl

variable {n : ℕ} (hn : 1 ≤ n) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 3]
variable (ι : reeLaurentClosure n →+* Ω) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : Ω)]
variable (k : Type) [Field k] [CharP k 3] [IsAlgClosed k]
local notation "T" => primeCoefficientField 3 ℓ
local notation "Γ" => ReeLaurentAbsoluteGaloisGroup n
local notation "β" => reeLaurentInertiaQuotient n
local notation "J" => ReeCriticalLabel n
local notation "V" => CompactHOne (primeCoefficientField 3 ℓ) (GaussianProper.affineInclusion (K := k))
local notation "z" => signedCubicEigenvalue ℓ
local notation "U" => Module.End.eigenspace (gaussianGenerator (k := k) (primeCoefficientField 3 ℓ)) (signedCubicEigenvalue ℓ)
local instance : Fintype (ReeField n) := Fintype.ofFinite _

variable (S : SignedSelectedComparison hn ι ℓ k)
  (σ : ReeLaurentAbsoluteGaloisGroup n → Ω ≃+* Ω)
  (he : ∀ g x, σ g (ι x) = ι (g x))

structure SignedChartTransitions where
  data : Γ → ReeTransitionData n
  natural (g : Γ) : SignedModelNaturality hn ι ℓ k S g (σ g) (he g) (data g)
  origin (g : Γ) : (data g).originShift = 0
  sign (g : Γ) : ((signedChartTameMultiplier hn ι g ^ ((q n - 1) / 2) : Ωˣ) : Ω) =
    (if (data g).originSign then -1 else 1)
  kernel (g : Γ) : β g = 1 → ∀ i, (data g).criticalPerm i = i ∧
    (data g).transverseSign i = (data g).sheetSign i ∧ (data g).cubicShift i = 0
  center : ∃ (c : ReeField n) (g : Γ) (i : J),
    β g = borelWild n (ThreeGroup.central c) ∧ (data g).cubicShift i ≠ 0

variable (d : SignedChartTransitions hn ι ℓ k S σ he)
  (comp : RelativeProductCompactBaseChange ℓ (primeCoefficientField 3 ℓ))
  (coproduct : FiniteCompactCoproductCoordinates (primeCoefficientField 3 ℓ))
  (laws : GaussianDeckPullbackLaws (k := k) (primeCoefficientField 3 ℓ))
  (neg : GaussianReflectionNeg k (primeCoefficientField 3 ℓ))
  (M : SignedFourierStalkMonodromy hn ι ℓ)

local notation "res" => signedResidueStalkIso hn ι ℓ k comp S
local notation "lines" => reeSelectedCoordinates n k T coproduct laws neg z
local notation "ρ" => (SignedFourierStalkMonodromy.global hn ι ℓ M).comp (reeLaurentInertiaToGlobalFundamentalGroup n)

include d comp coproduct laws neg M in
theorem signedFourierBorelFromTransitions [FiniteDimensional T V] :
    ∃ w : Representation T (BorelGroup n) (J → U), finrank T (J → U) = q n * (q n - 1) ∧
      (∃ c v, w (borelWild n (ThreeGroup.central c)) v ≠ v) ∧
      Nonempty (Representation.Equiv ρ (((borelQuadraticLine (E := T) n).prod w).comp β)) := by
  let e := (res).trans lines
  have rank : finrank T (signedSelectedResidue (n := n) ℓ k) = Fintype.card (Option J) := by
    rw [← (res).finrank_eq, Module.finrank_eq_card_basis M.basis, Fintype.card_fin]
    simp only [ReeCriticalLabel, Fintype.card_option, Fintype.card_prod, Fintype.card_units, finiteConstants_card]
    have h := D_sub_one n
    rw [Nat.mul_comm (q n - 1) (q n)]
    omega
  have line := reeSelectedCoordinates_rank n k T coproduct laws neg z rank
  let basis := (Module.nonempty_linearEquiv_of_finrank_eq_one line).some.symm
  have act (g : Γ) := signedSelectedStalk_action hn ι ℓ k comp S M g (σ g) (he g)
    (d.data g) (d.natural g)
  apply signedScalarChartDescent ρ e basis z (signedCubicEigenvalue_primitive ℓ) d.data
  · intro g x
    apply Subtype.ext
    rw [reflect_coe]
    have h := reeSelectedCoordinates_origin n k T coproduct laws neg z (d.data g) (res x) (res (ρ g x)) (act g x)
    rw [d.origin g] at h
    simpa only [e, LinearEquiv.trans_apply, ZMod.val_zero, pow_zero, one_smul] using h
  · exact fun g => signedChartOriginSign_scalar hn ι g (d.data g).originSign (d.sign g) T
  · intro g x i
    apply Subtype.ext
    rw [Submodule.coe_smul, reflect_coe]
    exact reeSelectedCoordinates_critical n k T coproduct laws neg z (d.data g) (res x) (res (ρ g x)) (act g x) i
  · exact d.kernel
  · exact d.center

end Ree.RationalEquationField
