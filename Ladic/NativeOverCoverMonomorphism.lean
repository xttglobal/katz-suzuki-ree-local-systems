/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOverCoverHomDetection

/-! Monomorphisms are detected on the slice cover. This is a
cancellation proof using the over-cover hom detection, without an
additional stalk-coordinate construction. -/
noncomputable section
universe u v
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeModuleHom_mono_of_overCover {X : Scheme.{u}} {M N : X.Modules}
    {ι : Type v} (U : ι → X.Opens) (cover : ∀ x : X, ∃ i, x ∈ U i)
    (σ : M ⟶ N) (hσ : ∀ i, Mono (σ.over (U i))) : Mono σ := by
  constructor
  intro P f g h
  apply nativeModuleHom_eq_of_overCover U cover
  intro i
  letI : Mono (σ.over (U i)) := hσ i
  apply (cancel_mono (σ.over (U i))).mp
  let F := SheafOfModules.overFunctor X.ringCatSheaf (U i)
  change F.map f ≫ F.map σ = F.map g ≫ F.map σ
  exact (F.map_comp f σ).symm.trans ((congrArg F.map h).trans (F.map_comp g σ))

end Ladic
