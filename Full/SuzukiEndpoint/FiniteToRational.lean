/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFiniteChartRecovery
import CompactProperRationalSpecialization
import Ladic.EllAdicHOnePullbackLaws

/-! # From a finite-level chart image to fixed vectors modulo a kernel

Let `f_r : H¹(P₀, ℤ/ℓʳ) → T_r` and `g_r : H¹(P, ℤ/ℓʳ) → T_r` be compatible
families of chart restrictions, with every `f_r` injective and the image of
`f_r` contained in the image of `g_r`. Suppose a family of automorphisms acts
on `T` compatibly with `g` along proper automorphisms of `P`, and trivially on
the image of `f` (they cover the identity of `P₀`). Then, in compact
cohomology `H = H¹_c(U, E)` of an open `U ⊆ P` whose forget-supports map is
bijective, the subspaces `W = Φ⁻¹(im f_ℚ)` and `K = ker Φ` (with `Φ` the
rational chart restriction) satisfy `K ≤ W`, `dim W - dim K ≥ dim H₀` for any
`H₀` injecting into `E ⊗ H¹(P₀, ℚ_ℓ)`, and every automorphism acts trivially
on `W / K`.

This is the Suzuki replacement for the Ree criterion
`Ree.RationalEquationField.signedProperOfFiniteCharts`; the Ree criterion
inverts the restriction (equal Betti numbers), which is impossible for Suzuki,
where `dim H¹_c(X) = 2D + e - 1 > 2D` with `e = q + 1 - 2h ≥ 5` (`Suzuki.e`,
`SuzukiAmbientRank.lean`). -/
noncomputable section
namespace Suzuki.SuzukiEndpoint
open CategoryTheory Ladic AlgebraicGeometry Katz.FiniteCoefficients Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 150000
attribute [local irreducible] Ladic.largeCoefficientGlobalCohomology
universe u

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
    [FiniteDimensional ℚ_[ℓ] E] [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E] [CharZero E]
  {P₀ P : Scheme.{0}} (T : ℕ → Type u) [∀ r, AddCommGroup (T r)] [∀ r, Module (ZMod (ℓ^r)) (T r)]
local instance levelPadic (r : ℕ) : Module ℤ_[ℓ] (T r) := Module.compHom _ (PadicInt.toZModPow r)

theorem rationalProperAction_refl : rationalProperAction ℓ (Iso.refl P₀) = LinearMap.id := by
  unfold rationalProperAction
  have h : ellAdicCohomologyPullbackLinearMap (Iso.refl P₀).hom ℓ 1 = LinearMap.id :=
    LinearMap.ext fun x => ellAdicHOnePullback_id ℓ P₀ x
  rw [h]
  exact LinearMap.baseChange_id

/-- The forget-supports map followed by the comparison with rational
ℓ-adic cohomology of the proper curve (the non-bijective form of
`compactProperRational`). -/
def compactToProperRational {k : Type} [Field k] {U : Scheme.{0}} (j : U ⟶ P₀) [IsOpenImmersion j]
    (p : P₀ ⟶ Spec (.of k)) [IsProper p] :
    CompactHOne E j →ₗ[E] E ⊗[ℚ_[ℓ]] ProperRationalHOne ℓ P₀ :=
  (continuousFieldUnitModuleCohomologyEquiv P₀ E 1 ≪≫ₗ (properFieldHOneEquiv ℓ E p).symm ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[ℓ] ℚ_[ℓ] E E _).symm).toLinearMap ∘ₗ
    compactToProperHOne E j

theorem compactToProperRational_injective {k : Type} [Field k] {U : Scheme.{0}} (j : U ⟶ P₀)
    [IsOpenImmersion j] (p : P₀ ⟶ Spec (.of k)) [IsProper p]
    (inj : Function.Injective (compactToProperHOne E j)) :
    Function.Injective (compactToProperRational ℓ E j p) := by
  unfold compactToProperRational
  rw [LinearMap.coe_comp]
  exact (LinearEquiv.injective _).comp inj

theorem fixedModKernel_of_finiteCharts [∀ r, Finite (ellAdicFiniteHOne P ℓ r)]
    (f : ∀ r, ellAdicFiniteHOne P₀ ℓ r →+ T r) (g : ∀ r, ellAdicFiniteHOne P ℓ r →+ T r)
    (next : ∀ r, T (r+1) → T r)
    (nf : ∀ r x, next r (f (r+1) x) = f r (ellAdicFiniteHOneTransition P₀ ℓ r x))
    (ng : ∀ r y, next r (g (r+1) y) = g r (ellAdicFiniteHOneTransition P ℓ r y))
    (inj : ∀ r, Function.Injective (f r)) (im : ∀ r x, ∃ y, g r y = f r x)
    {k : Type} [Field k] {U : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [IsProper p]
    (bij : Function.Bijective (compactToProperHOne E j)) [FiniteDimensional E (CompactHOne E j)]
    {H₀ : Type*} [AddCommGroup H₀] [Module E H₀]
    (ι₀ : H₀ →ₗ[E] E ⊗[ℚ_[ℓ]] ProperRationalHOne ℓ P₀) (hι₀ : Function.Injective ι₀)
    {I : Type} (pair : I → CompactPairAut j) (w : I → ∀ r, T r →+ T r)
    (natural₀ : ∀ i r x, f r (ellAdicFiniteCohomologyPullback (𝟙 P₀) ℓ r 1 x) = w i r (f r x))
    (natural₁ : ∀ i r y,
      g r (ellAdicFiniteCohomologyPullback (pair i).proper.hom ℓ r 1 y) = w i r (g r y)) :
    ∃ Wsp Ksp : Submodule E (CompactHOne E j), Ksp ≤ Wsp ∧
      Module.finrank E H₀ + Module.finrank E Ksp ≤ Module.finrank E Wsp ∧
      ∀ i, ∀ y ∈ Wsp, compactHOneAction E (pair i) y - y ∈ Ksp := by
  classical
  let fR := ordinaryChartRational ℓ T f
  let gR := ordinaryChartRational ℓ T g
  have hfR : Function.Injective fR := ordinaryChartRational_injective ℓ T f inj
  have hrange : LinearMap.range fR ≤ LinearMap.range gR :=
    ordinaryChartRational_image ℓ T f g next nf ng im
  -- A rational lift of the residue restriction through the generic one.
  obtain ⟨h, hh⟩ : ∃ h : ProperRationalHOne ℓ P₀ →ₗ[ℚ_[ℓ]] ProperRationalHOne ℓ P,
      gR ∘ₗ h = fR := by
    have hmem : ∀ x, fR x ∈ LinearMap.range gR := fun x => hrange ⟨x, rfl⟩
    obtain ⟨h, hh⟩ := Module.projective_lifting_property gR.rangeRestrict
      (LinearMap.codRestrict (LinearMap.range gR) fR hmem) (LinearMap.surjective_rangeRestrict gR)
    refine ⟨h, LinearMap.ext fun x => ?_⟩
    have := congrArg Subtype.val (LinearMap.congr_fun hh x)
    simpa using this
  -- Actions on the chart side.
  let Wq : I → _ := fun i => (chartProductAction ℓ T (w i)).baseChange ℚ_[ℓ]
  have hfix : ∀ i, Wq i ∘ₗ fR = fR := by
    intro i
    have := ordinaryChartRational_action ℓ T f (Iso.refl P₀) (w i) (natural₀ i)
    rw [rationalProperAction_refl, LinearMap.comp_id] at this
    exact this.symm
  have hgen : ∀ i, gR ∘ₗ rationalProperAction ℓ (pair i).proper = Wq i ∘ₗ gR := fun i =>
    ordinaryChartRational_action ℓ T g (pair i).proper (w i) (natural₁ i)
  -- Transport to compact cohomology.
  let cpr := compactProperRational ℓ E j p bij
  let Φ := gR.baseChange E ∘ₗ cpr.toLinearMap
  let Ψ := fR.baseChange E ∘ₗ ι₀
  have hΨ : Function.Injective Ψ := by
    have hb : Function.Injective (fR.baseChange E) := by
      rw [LinearMap.baseChange_eq_ltensor]
      exact Module.Flat.lTensor_preserves_injective_linearMap fR hfR
    exact hb.comp hι₀
  have hΦ : ∀ i y, Φ (compactHOneAction E (pair i) y) = (Wq i).baseChange E (Φ y) := by
    intro i y
    change gR.baseChange E (cpr (compactHOneAction E (pair i) y)) =
      (Wq i).baseChange E (gR.baseChange E (cpr y))
    rw [compactProperRational_action, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hgen i,
      LinearMap.baseChange_comp, LinearMap.comp_apply]
  have hΨfix : ∀ i x, (Wq i).baseChange E (Ψ x) = Ψ x := by
    intro i x
    change (Wq i).baseChange E (fR.baseChange E (ι₀ x)) = fR.baseChange E (ι₀ x)
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hfix i]
  have hlift : ∀ x, Φ (cpr.symm (h.baseChange E (ι₀ x))) = Ψ x := by
    intro x
    change gR.baseChange E (cpr (cpr.symm (h.baseChange E (ι₀ x)))) = fR.baseChange E (ι₀ x)
    rw [LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hh]
  let Wsp := (LinearMap.range Ψ).comap Φ
  let Ksp := LinearMap.ker Φ
  have hKW : Ksp ≤ Wsp := by
    intro y hy
    change Φ y ∈ LinearMap.range Ψ
    rw [LinearMap.mem_ker.mp hy]
    exact Submodule.zero_mem _
  refine ⟨Wsp, Ksp, hKW, ?_, ?_⟩
  · let Φw := Φ.domRestrict Wsp
    have hrn := LinearMap.finrank_range_add_finrank_ker Φw
    have hker : Module.finrank E (LinearMap.ker Φw) = Module.finrank E Ksp := by
      have e : LinearMap.ker Φw = Ksp.comap Wsp.subtype := by
        ext y
        simp [Φw, Ksp, LinearMap.mem_ker]
      rw [e]
      exact (Submodule.comapSubtypeEquivOfLe hKW).finrank_eq
    have hle : LinearMap.range Ψ ≤ LinearMap.range Φw := by
      rintro _ ⟨x, rfl⟩
      refine ⟨⟨cpr.symm (h.baseChange E (ι₀ x)), ?_⟩, ?_⟩
      · change Φ _ ∈ LinearMap.range Ψ
        rw [hlift]
        exact ⟨x, rfl⟩
      · exact (LinearMap.domRestrict_apply _ _ _).trans (hlift x)
    have hdim : Module.finrank E (LinearMap.range Ψ) ≤ Module.finrank E (LinearMap.range Φw) :=
      Submodule.finrank_mono hle
    rw [LinearMap.finrank_range_of_inj hΨ] at hdim
    omega
  · intro i y hy
    obtain ⟨x, hx⟩ := hy
    change Φ (compactHOneAction E (pair i) y - y) = 0
    rw [map_sub, hΦ, ← hx, hΨfix, sub_self]

end Suzuki.SuzukiEndpoint
