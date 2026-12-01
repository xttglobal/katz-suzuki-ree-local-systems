/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Sites.LocallyBijective

@[expose] public section
open CategoryTheory Opposite
universe u v w r
namespace Ladic

/-- Raising the coefficient universe preserves local surjectivity. -/
theorem abUlift_locallySurjective {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) {F G : Cᵒᵖ ⥤ Ab.{w}} (a : F ⟶ G)
    [Presheaf.IsLocallySurjective J a] :
    Presheaf.IsLocallySurjective J (Functor.whiskerRight a AddCommGrpCat.uliftFunctor.{r, w}) where
  imageSieve_mem {U} x := by
    have he : Presheaf.imageSieve (Functor.whiskerRight a AddCommGrpCat.uliftFunctor.{r, w}) x =
        Presheaf.imageSieve a x.down := by
      ext V f
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨y.down, congrArg ULift.down hy⟩
      · rintro ⟨y, hy⟩
        exact ⟨ULift.up y, congrArg ULift.up hy⟩
    rw [he]
    exact Presheaf.imageSieve_mem J a x.down

/-- Raising the coefficient universe preserves local injectivity. -/
theorem abUlift_locallyInjective {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) {F G : Cᵒᵖ ⥤ Ab.{w}} (a : F ⟶ G)
    [Presheaf.IsLocallyInjective J a] :
    Presheaf.IsLocallyInjective J (Functor.whiskerRight a AddCommGrpCat.uliftFunctor.{r, w}) where
  equalizerSieve_mem {U} x y h := by
    have he : Presheaf.equalizerSieve x y =
        Presheaf.equalizerSieve (F := F) x.down y.down := by
      ext V f
      change ULift.up (F.map f.op x.down) = ULift.up (F.map f.op y.down) ↔ _
      constructor
      · exact congrArg ULift.down
      · exact congrArg ULift.up
    rw [he]
    exact Presheaf.equalizerSieve_mem J a x.down y.down (congrArg ULift.down h)

end Ladic
