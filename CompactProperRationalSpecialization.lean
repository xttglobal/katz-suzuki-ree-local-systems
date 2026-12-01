/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyProperComparison
import FiniteCompactDisjoint

/-! For curves whose boundary has one point per component, it suffices
to compare ordinary rational cohomology on the two proper curves. Change
of coefficients, extension to the Fourier character field and
equivariance on the compact groups follow from the proved maps. The
automorphisms may move the ground field. -/
noncomputable section
namespace Katz.FiniteCoefficients
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Ladic Katz.GaussChartSpecialization
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 130000
attribute [local irreducible] largeCoefficientGlobalCohomology

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
    [FiniteDimensional ℚ_[ℓ] E] [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]
variable [CharZero E]
abbrev ProperRationalHOne (P : Scheme.{0}) := ℚ_[ℓ] ⊗[ℤ_[ℓ]] P.EllAdicCohomology ℓ 1
def rationalProperAction {P : Scheme.{0}} (a : P ≅ P) : ProperRationalHOne ℓ P →ₗ[ℚ_[ℓ]] ProperRationalHOne ℓ P :=
  (ellAdicCohomologyPullbackLinearMap a.hom ℓ 1).baseChange ℚ_[ℓ]

variable {k : Type} [Field k] {P U : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ Spec (.of k)) [IsProper p] (bij : Function.Bijective (compactToProperHOne E j))
def compactProperRational :
    CompactHOne E j ≃ₗ[E] (E ⊗[ℚ_[ℓ]] ProperRationalHOne ℓ P) :=
  (LinearEquiv.ofBijective (compactToProperHOne E j) bij) ≪≫ₗ
   continuousFieldUnitModuleCohomologyEquiv P E 1 ≪≫ₗ (properFieldHOneEquiv ℓ E p).symm ≪≫ₗ
   (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[ℓ] ℚ_[ℓ] E E _).symm

theorem compactProperRational_action (a : CompactPairAut j) (x : CompactHOne E j) :
    compactProperRational ℓ E j p bij (compactHOneAction E a x) =
      (rationalProperAction ℓ a.proper).baseChange E (compactProperRational ℓ E j p bij x) := by
  let native := continuousFieldUnitModuleCohomologyEquiv P E 1
  let cmp := properFieldHOneEquiv ℓ E p
  let forget := LinearEquiv.ofBijective (compactToProperHOne E j) bij
  let can := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[ℓ] ℚ_[ℓ] E E (P.EllAdicCohomology ℓ 1)
  let t := ellAdicCohomologyPullbackLinearMap a.proper.hom ℓ 1
  have h : cmp.symm (native (forget (compactHOneAction E a x))) = t.baseChange E (cmp.symm (native (forget x))) := by
    apply cmp.injective
    rw [LinearEquiv.apply_symm_apply,properFieldHOneEquiv_pullback,LinearEquiv.apply_symm_apply]
    have hn := LinearMap.congr_fun (compactToProperHOne_naturality E a) x
    simp only [LinearMap.comp_apply] at hn
    change native (compactToProperHOne E j (compactHOneAction E a x)) = _
    rw [hn]
    exact nativeFieldForward_geometricPullback a.proper E 1 (forget x)
  change can.symm (cmp.symm (native (forget _))) = _
  rw [h]
  let y := cmp.symm (native (forget x))
  change can.symm (t.baseChange E y) = (t.baseChange ℚ_[ℓ]).baseChange E (can.symm y)
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add,hz,hw]
  | tmul a z => simp [can,LinearMap.baseChange_tmul,TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]

theorem injective_fieldBaseChange {F K : Type*} [Field F] [Field K] [Algebra F K] {V W : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (h : Function.Injective f) :
    Function.Injective (f.baseChange K) := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  have eq : (g.baseChange K).comp (f.baseChange K) = LinearMap.id := by rw [← LinearMap.baseChange_comp,hg,LinearMap.baseChange_id]
  exact (show Function.LeftInverse (g.baseChange K) (f.baseChange K) from fun x => LinearMap.congr_fun eq x).injective

variable {l : Type} [Field l] {Q W : Scheme.{0}} (i : W ⟶ Q) [IsOpenImmersion i]
  (q : Q ⟶ Spec (.of l)) [IsProper q] (bij' : Function.Bijective (compactToProperHOne E i))
  (sp : ProperRationalHOne ℓ P →ₗ[ℚ_[ℓ]] ProperRationalHOne ℓ Q)
local notation "e₀" => compactProperRational ℓ E j p bij
local notation "e₁" => compactProperRational ℓ E i q bij'
def rationalSpecializationOnCompact : CompactHOne E j →ₗ[E] CompactHOne E i :=
  (e₁).symm.toLinearMap.comp ((sp.baseChange E).comp (e₀).toLinearMap)

theorem rationalSpecializationOnCompact_injective (h : Function.Injective sp) :
    Function.Injective (rationalSpecializationOnCompact ℓ E j p bij i q bij' sp) :=
  (e₁).symm.injective.comp ((injective_fieldBaseChange sp h).comp (e₀).injective)

theorem rationalSpecializationOnCompact_natural (a : CompactPairAut j) (b : CompactPairAut i)
    (comm : sp.comp (rationalProperAction ℓ a.proper) = (rationalProperAction ℓ b.proper).comp sp) :
    SmoothChartHOneNatural E (rationalSpecializationOnCompact ℓ E j p bij i q bij' sp) a b := by
  apply LinearMap.ext
  intro x
  apply (e₁).injective
  change (e₁) ((e₁).symm (sp.baseChange E ((e₀) (compactHOneAction E a x)))) =
    (e₁) (compactHOneAction E b ((e₁).symm (sp.baseChange E ((e₀) x))))
  rw [LinearEquiv.apply_symm_apply,compactProperRational_action,compactProperRational_action,LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (by simpa only [LinearMap.baseChange_comp] using congrArg (fun f => LinearMap.baseChange E f) comm) _

end Katz.FiniteCoefficients
