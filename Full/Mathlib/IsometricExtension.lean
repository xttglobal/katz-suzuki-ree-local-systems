/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiCompletedRigiditySource
import Full.Mathlib.LaurentCompletion

/-!
# `Suzuki.ChartInertia.IsometricAutomorphismExtension`: the cases the library uses

The library hypothesis `IsometricAutomorphismExtension` quantifies over an arbitrary base field `M`
(not complete, any rank-one `v`, infinite algebraic extensions); as stated it needs the conjugation
theorem for valuations, which Mathlib lacks. Here:

* `ChartIso.extend_of_dense` : an isometric automorphism of a dense subfield of a complete
  real-valued field extends to an isometric automorphism of the whole field (completion step).
* `ChartIso.isometricExtension_complete` : the narrowed statement — the same conclusion as
  `IsometricAutomorphismExtension` when the base `M` is complete and nontrivially valued (extend `σ`
  to the algebraic closure of `M` in `Ω` by `IsAlgClosure.equivOfEquiv`; it is isometric by
  uniqueness of the extension over the complete base (`spectralNorm_unique_field_norm_ext`); then
  `extend_of_dense`).
* The two places in the library where the hypothesis is actually *applied*, proved without it:
  - `Suzuki.ChartInertia.borel_surjective_free` (replaces `borel_surjective`,
    SuzukiBorelQuotient.lean:65);
  - `Suzuki.GrossMonodromy.closureAlgebraicCore_lift_free` (replaces `closureAlgebraicCore_lift`,
    SuzukiCompletedRigiditySource.lean:27; it also drops `std : CompleteValuationTheory`).
-/

noncomputable section

open Ladic Polynomial
open scoped NNReal

namespace ChartIso

/-! ### Completion step -/

section Dense

variable {Ω A : Type} [Field Ω] [Field A] (v : Valuation Ω ℝ≥0)
  [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))] (i : A →+* Ω)

theorem norm_of_isometry {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0) (x : X) : ‖f x‖ = ‖x‖ := by
  rw [← dist_zero_right, ← dist_zero_right, ← h0, hf.dist_eq]

/-- An isometric automorphism of a dense subfield extends to the complete field. -/
theorem extend_of_dense
    (hd : DenseRange (fun a => WithAbs.toAbs (valuationRealAbsoluteValue v) (i a)))
    (τ₀ : A ≃+* A) (hτ : ∀ a, v (i (τ₀ a)) = v (i a)) :
    ∃ τ : Ω ≃+* Ω, (∀ z, v (τ z) = v z) ∧ ∀ a, τ (i a) = i (τ₀ a) := by
  let W := WithAbs (valuationRealAbsoluteValue v)
  let vA : Valuation A ℝ≥0 := v.comap i
  let NA := WithAbs (valuationRealAbsoluteValue vA)
  let ι : NA →+* W := (WithAbs.equiv (valuationRealAbsoluteValue v)).symm.toRingHom.comp
    (i.comp (WithAbs.equiv (valuationRealAbsoluteValue vA)).toRingHom)
  have hι : Isometry ι := AddMonoidHomClass.isometry_of_norm ι (fun _ => rfl)
  let e0 : UniformSpace.Completion NA →+* W := hι.extensionHom
  have he0 : Isometry e0 := hι.completion_extension
  have he0c : ∀ x : NA, e0 x = ι x := fun x => hι.extensionHom_coe x
  have hsurj : Function.Surjective e0 := by
    have hcl : IsClosed (Set.range e0) := he0.isClosedEmbedding.isClosed_range
    have hdr : Dense (Set.range e0) := by
      refine hd.mono ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨((WithAbs.toAbs (valuationRealAbsoluteValue vA) a : NA) :
        UniformSpace.Completion NA), he0c _⟩
    rw [← Set.range_eq_univ, ← hcl.closure_eq, hdr.closure_eq]
  let e : UniformSpace.Completion NA ≃+* W := RingEquiv.ofBijective e0 ⟨he0.injective, hsurj⟩
  have he : ∀ x, e x = e0 x := fun _ => rfl
  let τN : NA ≃+* NA := ((WithAbs.equiv (valuationRealAbsoluteValue vA)).trans τ₀).trans
    (WithAbs.equiv (valuationRealAbsoluteValue vA)).symm
  have hτN : Isometry τN := AddMonoidHomClass.isometry_of_norm τN (fun x => by
    change ((v (i (τ₀ x.ofAbs)) : ℝ≥0) : ℝ) = (v (i x.ofAbs) : ℝ)
    rw [hτ])
  have hτN' : Isometry τN.symm := AddMonoidHomClass.isometry_of_norm τN.symm (fun x => by
    change ((v (i (τ₀.symm x.ofAbs)) : ℝ≥0) : ℝ) = (v (i x.ofAbs) : ℝ)
    have := hτ (τ₀.symm x.ofAbs)
    rw [RingEquiv.apply_symm_apply] at this
    rw [this])
  let T := UniformSpace.Completion.mapRingEquiv τN hτN.continuous hτN'.continuous
  have hT : ∀ y, T y = UniformSpace.Completion.map τN y := fun _ => rfl
  have hTiso : Isometry T := by
    have : Isometry (UniformSpace.Completion.map τN) := hτN.completion_map
    exact this
  let τW : W ≃+* W := (e.symm.trans T).trans e
  let τ : Ω ≃+* Ω := ((WithAbs.equiv (valuationRealAbsoluteValue v)).symm.trans τW).trans
    (WithAbs.equiv (valuationRealAbsoluteValue v))
  refine ⟨τ, fun z => ?_, fun a => ?_⟩
  · apply NNReal.eq
    change ‖τW (WithAbs.toAbs _ z)‖ = ‖(WithAbs.toAbs (valuationRealAbsoluteValue v) z : W)‖
    change ‖e (T (e.symm (WithAbs.toAbs _ z)))‖ = _
    rw [he, norm_of_isometry he0 (map_zero e0), norm_of_isometry hTiso (map_zero T),
      ← norm_of_isometry he0 (map_zero e0) (e.symm _), ← he, RingEquiv.apply_symm_apply]
  · have h1 : e.symm (WithAbs.toAbs (valuationRealAbsoluteValue v) (i a)) =
        ((WithAbs.toAbs (valuationRealAbsoluteValue vA) a : NA) : UniformSpace.Completion NA) := by
      rw [RingEquiv.symm_apply_eq, he, he0c]
      rfl
    change (e (T (e.symm (WithAbs.toAbs _ (i a))))).ofAbs = i (τ₀ a)
    rw [h1, hT, UniformSpace.Completion.map_coe hτN.uniformContinuous, he, he0c]
    rfl

end Dense

/-! ### Uniqueness over a complete base -/

section Complete

variable {M : Type} [Field M] (w : Valuation M ℝ≥0)

instance ultra (w : Valuation M ℝ≥0) :
    IsUltrametricDist (WithAbs (valuationRealAbsoluteValue w)) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (fun x y => by
    change (w (x.ofAbs + y.ofAbs) : ℝ) ≤ max (w x.ofAbs : ℝ) (w y.ofAbs : ℝ)
    exact_mod_cast w.map_add _ _)

/-- A nontrivially normed structure on the base. -/
@[reducible] def nnf (w : Valuation M ℝ≥0) [hw : w.IsNontrivial] :
    NontriviallyNormedField (WithAbs (valuationRealAbsoluteValue w)) :=
  NontriviallyNormedField.ofNormNeOne (by
    obtain ⟨x, hx0, hx1⟩ := hw.exists_val_nontrivial
    refine ⟨WithAbs.toAbs _ x, by rw [Ne, WithAbs.toAbs_eq_zero]; exact fun h => hx0 (by
      rw [h, map_zero]), ?_⟩
    change ((w x : ℝ)) ≠ 1
    exact_mod_cast hx1)

theorem isAlgebraic_withAbs (L : Type) [Field L] [Algebra M L] [Algebra.IsAlgebraic M L] :
    Algebra.IsAlgebraic (WithAbs (valuationRealAbsoluteValue w)) L := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := M) x
  refine ⟨p.map (WithAbs.equiv (valuationRealAbsoluteValue w)).symm.toRingHom,
    (Polynomial.map_ne_zero_iff (WithAbs.equiv _).symm.injective).mpr hp, ?_⟩
  rw [aeval_def, eval₂_map]
  rw [aeval_def] at hx
  exact hx

/-- Uniqueness of the extension of a complete nontrivial `w` to an algebraic extension. -/
theorem unique_of_complete [w.IsNontrivial]
    [CompleteSpace (WithAbs (valuationRealAbsoluteValue w))]
    (L : Type) [Field L] [Algebra M L] [Algebra.IsAlgebraic M L] (v₁ v₂ : Valuation L ℝ≥0)
    (h₁ : ∀ x, v₁ (algebraMap M L x) = w x) (h₂ : ∀ x, v₂ (algebraMap M L x) = w x) :
    v₁ = v₂ := by
  letI := nnf w
  haveI := isAlgebraic_withAbs w L
  have key : ∀ u : Valuation L ℝ≥0, (∀ x, u (algebraMap M L x) = w x) →
      ∀ y, (u y : ℝ) = spectralNorm (WithAbs (valuationRealAbsoluteValue w)) L y := by
    intro u hu y
    exact spectralNorm_unique_field_norm_ext (f := valuationRealAbsoluteValue u)
      (fun x => by
        change ((u (algebraMap M L x.ofAbs)) : ℝ) = _
        rw [hu]
        rfl) y
  ext y
  exact (key v₁ h₁ y).trans (key v₂ h₂ y).symm

/-- **Narrowed `IsometricAutomorphismExtension`**: the base `M` is complete and nontrivially valued
for the restriction of `v`. -/
theorem isometricExtension_complete {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosed Ω]
    (v : Valuation Ω ℝ≥0) [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
    [(v.comap (algebraMap M Ω)).IsNontrivial]
    [CompleteSpace (WithAbs (valuationRealAbsoluteValue (v.comap (algebraMap M Ω))))]
    (hd : Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic M x.ofAbs})
    (σ : M ≃+* M) (hσ : ∀ x, v (algebraMap M Ω (σ x)) = v (algebraMap M Ω x)) :
    ∃ τ : Ω ≃+* Ω, (∀ z, v (τ z) = v z) ∧ ∀ x, τ (algebraMap M Ω x) = algebraMap M Ω (σ x) := by
  let A := algebraicClosure M Ω
  let i : A →+* Ω := algebraMap A Ω
  let τ₀ : A ≃+* A := IsAlgClosure.equivOfEquiv A A σ
  have hτ₀ : ∀ x : M, τ₀ (algebraMap M A x) = algebraMap M A (σ x) :=
    IsAlgClosure.equivOfEquiv_algebraMap A A σ
  have hiM : ∀ x : M, i (algebraMap M A x) = algebraMap M Ω x := fun x =>
    (IsScalarTower.algebraMap_apply M A Ω x).symm
  have huniq := unique_of_complete (v.comap (algebraMap M Ω)) A (v.comap i)
    ((v.comap i).comap τ₀.toRingHom)
    (fun x => by simp only [Valuation.comap_apply]; rw [hiM])
    (fun x => by
      simp only [Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hτ₀, hiM, hσ])
  have hτ : ∀ a, v (i (τ₀ a)) = v (i a) := fun a =>
    (congrArg (fun u : Valuation A ℝ≥0 => u a) huniq).symm
  have hdr : DenseRange (fun a : A => WithAbs.toAbs (valuationRealAbsoluteValue v) (i a)) := by
    refine hd.mono ?_
    intro x hx
    exact ⟨⟨x.ofAbs, (mem_algebraicClosure_iff (F := M) (E := Ω)).mpr hx⟩, rfl⟩
  obtain ⟨τ, hiso, hcomm⟩ := extend_of_dense v i hdr τ₀ hτ
  refine ⟨τ, hiso, fun x => ?_⟩
  rw [← hiM, hcomm, hτ₀, hiM]

end Complete

end ChartIso

#print axioms ChartIso.extend_of_dense
#print axioms ChartIso.isometricExtension_complete
