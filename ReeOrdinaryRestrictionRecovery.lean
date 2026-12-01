/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeProperRationalExhaustion
import Mathlib.Algebra.Module.Projective

/-! Recover the map on the two proper curves from ordinary restrictions.
An extension-by-zero argument need only establish containment of the
two images. Functoriality on ordinary cohomology then forces
equivariance of the unique transfer. -/
noncomputable section
namespace Katz.FiniteCoefficients
open Module
variable {F : Type*} [Field F] {X Y T : Type*} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [AddCommGroup T] [Module F T] [FiniteDimensional F X] [FiniteDimensional F Y]
theorem ordinaryRestrictionRecovery (u : X →ₗ[F] T) (v : Y →ₗ[F] T) (hu : Function.Injective u)
    (rank : finrank F X = finrank F Y) (im : LinearMap.range u ≤ LinearMap.range v) :
    ∃ e : X ≃ₗ[F] Y, v.comp e.toLinearMap = u ∧ Function.Injective v ∧
      ∀ (a : X →ₗ[F] X) (b : Y →ₗ[F] Y) (w : T →ₗ[F] T),
        u.comp a = w.comp u → v.comp b = w.comp v → e.toLinearMap.comp a = b.comp e.toLinearMap := by
  let f := u.codRestrict (LinearMap.range v) (fun x => im ⟨x,rfl⟩)
  have onto : Function.Surjective v.rangeRestrict := fun ⟨_,y,eq⟩ => ⟨y,Subtype.ext eq⟩
  obtain ⟨m,hm⟩ := Module.projective_lifting_property v.rangeRestrict f onto
  have fac (x : X) : v (m x) = u x := congrArg Subtype.val (LinearMap.congr_fun hm x)
  have hi : Function.Injective m := fun x y eq => hu ((fac x).symm.trans ((congrArg v eq).trans (fac y)))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp hi
  have hv : Function.Injective v := by
    intro y z eq
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨x',rfl⟩ := hs z
    exact congrArg m (hu ((fac x).symm.trans (eq.trans (fac x'))))
  refine ⟨LinearEquiv.ofBijective m ⟨hi,hs⟩,LinearMap.ext fac,hv,?_⟩
  intro a b w ha hb
  ext x
  apply hv
  change v (m (a x)) = v (b (m x))
  rw [fac,(show u (a x) = w (u x) from LinearMap.congr_fun ha x),
    (show v (b (m x)) = w (v (m x)) from LinearMap.congr_fun hb _),fac]

end Katz.FiniteCoefficients
namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Ladic Katz Katz.GaussChartSpecialization
open Katz.FiniteCoefficients Ree.LaurentTower Module
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 140000
variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "k₀" => LaurentTower.Constants n
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "j₀" => reeResidueOpen n k₀
local notation "j₁" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero
local notation "p₀" => reeResidueStructure n k₀
local notation "p₁" => InfinityChart.gluedStructure n (sv : L₁) (sv).ne_zero
local notation "P₀" => reeResidueProper n k₀
local notation "P₁" => InfinityChart.gluedCurve n (sv : L₁) (sv).ne_zero
local notation "F" => ℚ_[ℓ]
local notation "V₀" => ProperRationalHOne ℓ P₀
local notation "V₁" => ProperRationalHOne ℓ P₁

theorem signedProperRationalRanks [NeZero (ℓ : k₀)] [NeZero (ℓ : L₁)]
    (rank : OnePoleArtinSchreierCompactHOne ℓ F) :
    Module.Finite F V₀ ∧ Module.Finite F V₁ ∧ finrank F V₀ = finrank F V₁ := by
  letI : IsProper (reeResidueStructure n k₀) :=
    Katz.FiniteProperCoproduct.finiteCoproduct_proper (reeResidueComponents n k₀)
      (fun _ => Ladic.GaussianProper.structureMap) (fun _ => inferInstance)
  let U := fun _ : ReeGaussianLabels n => Ladic.GaussianProper.affine (K := k₀)
  let P := reeResidueComponents n k₀
  let jj (i : ReeGaussianLabels n) : U i ⟶ P i := Ladic.GaussianProper.affineInclusion
  letI (i : ReeGaussianLabels n) : IsOpenImmersion (jj i) := inferInstanceAs (IsOpenImmersion (Ladic.GaussianProper.affineInclusion (K := k₀)))
  have diagram (i : ReeGaussianLabels n) : Sigma.ι U i ≫ (reeResidueAffineUnion n k₀).hom ≫ j₀ = jj i ≫ Sigma.ι P i :=
    reeResidueAffineUnion_ι n k₀ i
  have bij₀ := Katz.FiniteCompact.finiteCompactToProper_bijective F U P jj (reeResidueAffineUnion n k₀) j₀ diagram
    (fun _ => (gaussianOpen_compactRank (k := k₀) ℓ F rank).1)
  obtain ⟨bij,ft,dim⟩ := reeFibreCompactRankAndForget n (sv : L₁) (sv).ne_zero ℓ F rank
  obtain ⟨_,ft₀,dim₀⟩ := reeResidueCompactRank n (k := k₀) ℓ F rank (Katz.FiniteCompact.finiteDisjointCompactHOne F)
  letI := ft
  letI := ft₀
  let a := compactProperRational ℓ F j₀ p₀ bij₀ ≪≫ₗ TensorProduct.lid F V₀
  let b := compactProperRational ℓ F j₁ p₁ bij ≪≫ₗ TensorProduct.lid F V₁
  exact ⟨Module.Finite.of_surjective _ a.surjective, Module.Finite.of_surjective _ b.surjective,
    a.finrank_eq.symm.trans ((dim₀.trans dim.symm).trans b.finrank_eq)⟩

/-- The two ordinary restriction maps can take values in any common
chart cohomology group. A comparison of their images suffices; no
naturality of the compactly supported lift is used. -/
theorem signedProperRationalOfOrdinary [NeZero (ℓ : k₀)] [NeZero (ℓ : L₁)]
    (rank : OnePoleArtinSchreierCompactHOne ℓ F)
    {T : Type*} [AddCommGroup T] [Module F T] (u : V₀ →ₗ[F] T) (v : V₁ →ₗ[F] T)
    (injective : Function.Injective u) (im : LinearMap.range u ≤ LinearMap.range v)
    (natural : ∀ (t : ChartModelTransition (signedCompletedChartModels hn std)) (a : CompactPairAut j₀) (b : CompactPairAut j₁),
      a.affine.hom = Spec.map (CommRingCat.ofHom t.residual.toRingHom) →
      b.affine.hom = Spec.map (CommRingCat.ofHom t.ambient.toRingHom) →
      ∃ w : T →ₗ[F] T, u.comp (rationalProperAction ℓ a.proper) = w.comp u ∧ v.comp (rationalProperAction ℓ b.proper) = w.comp v) :
    SignedProperRationalSpecialization hn std ℓ := by
  obtain ⟨f₀,f₁,equal⟩ := signedProperRationalRanks hn std ℓ rank
  letI := f₀
  letI := f₁
  obtain ⟨e,_,_,comm⟩ := ordinaryRestrictionRecovery u v injective equal im
  refine ⟨e.toLinearMap,e.injective,fun t a b ha hb => ?_⟩
  obtain ⟨w,α,β⟩ := natural t a b ha hb
  exact comm _ _ w α β

end Ree.RationalEquationField
