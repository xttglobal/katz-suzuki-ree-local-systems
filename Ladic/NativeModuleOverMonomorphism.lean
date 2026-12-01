/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeOverCoverSectionFactorization

/-! Slice restriction preserves monomorphisms, so local cancellation
requires no extra local-monomorphism hypothesis. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {M N O P : X.Modules}

theorem nativeModuleOver_mono (f : M ⟶ N) [Mono f] (U : X.Opens) :
    Mono (f.over U) := by
  letI : HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over U)
      AddCommGrpCat.{u} := inferInstance
  letI : ((_root_.Opens.grothendieckTopology X).over U).WEqualsLocallyBijective
      AddCommGrpCat.{u} := inferInstance
  letI : (SheafOfModules.overFunctor X.ringCatSheaf U).IsRightAdjoint :=
    inferInstanceAs (SheafOfModules.pushforward
      (F := Over.forget U) (𝟙 (X.ringCatSheaf.over U))).IsRightAdjoint
  exact Functor.map_mono (SheafOfModules.overFunctor X.ringCatSheaf U) f

theorem nativeOverCoverSectionFactorization_of_mono {I : Type v}
    (U : I → X.Opens) (cover : ∀ x : X, ∃ a, x ∈ U a)
    (σ : O ⟶ M) [Mono σ] (μ : P ⟶ M)
    (e : ∀ a, P.over (U a) ≅ O.over (U a))
    (fac : ∀ a, (e a).hom ≫ σ.over (U a) = μ.over (U a)) :
    ∃ ν : P ≅ O, ν.hom ≫ σ = μ :=
  nativeOverCoverSectionFactorization_exists U cover σ μ
    (fun a => nativeModuleOver_mono σ (U a)) e fac

end Ladic
