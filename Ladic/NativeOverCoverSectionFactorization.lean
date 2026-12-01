/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeOverCoverHomDetection
public import Mathlib.CategoryTheory.Abelian.Basic

/-! Global cancellation of a monic section from slice frames. The
resulting isomorphism uses the cokernel and monoLift. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {O M P : X.Modules}

theorem nativeModuleOver_zero (U : X.Opens) : (0 : M ⟶ P).over U = 0 := by
  ext W m
  rfl

theorem nativeOverCoverSectionFactorization_exists {I : Type v}
    (U : I → X.Opens) (cover : ∀ x : X, ∃ a, x ∈ U a)
    (σ : O ⟶ M) [Mono σ] (μ : P ⟶ M)
    (hσ : ∀ a, Mono (σ.over (U a)))
    (e : ∀ a, P.over (U a) ≅ O.over (U a))
    (fac : ∀ a, (e a).hom ≫ σ.over (U a) = μ.over (U a)) :
    ∃ ν : P ≅ O, ν.hom ≫ σ = μ := by
  have hzero : μ ≫ cokernel.π σ = 0 := by
    apply nativeModuleHom_eq_of_overCover U cover
    intro a
    let F := SheafOfModules.overFunctor X.ringCatSheaf (U a)
    have hf : (e a).hom ≫ F.map σ = F.map μ := fac a
    have hF0 : F.map (0 : O ⟶ cokernel σ) = 0 := nativeModuleOver_zero (U a)
    have hP0 : F.map (0 : P ⟶ cokernel σ) = 0 := nativeModuleOver_zero (U a)
    change F.map (μ ≫ cokernel.π σ) = F.map (0 : P ⟶ cokernel σ)
    rw [Functor.map_comp, ← hf, Category.assoc, ← Functor.map_comp,
      cokernel.condition, hF0, comp_zero, hP0]
  let ν := Abelian.monoLift σ μ hzero
  have hν : ν ≫ σ = μ := Abelian.monoLift_comp σ μ hzero
  have he : ∀ a, ν.over (U a) = (e a).hom := by
    intro a
    letI := hσ a
    apply (cancel_mono (σ.over (U a))).mp
    let F := SheafOfModules.overFunctor X.ringCatSheaf (U a)
    change F.map ν ≫ F.map σ = (e a).hom ≫ F.map σ
    calc
      _ = F.map μ := by rw [← Functor.map_comp, hν]
      _ = _ := (fac a).symm
  letI : IsIso ν := nativeModuleHom_isIso_of_overCover U cover ν (by
    intro a
    rw [he a]
    infer_instance)
  exact ⟨asIso ν, hν⟩

end Ladic
