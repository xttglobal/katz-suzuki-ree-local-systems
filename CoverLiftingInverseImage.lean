/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Restrict

/-! The inverse image of a cocontinuous functor is precomposition
followed by sheafification (SGA 4 III, 2.3; Stacks 00XK).
This includes functors whose precomposition need not preserve sheaves. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u v w w'
variable {C D : Type u} [Category.{v} C] [Category.{v} D] (G : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (A : Type w) [Category.{w'} A] [HasSheafify J A]

def reductionInverseImage : Sheaf K A ⥤ Sheaf J A :=
  sheafToPresheaf K A ⋙ (Functor.whiskeringLeft _ _ A).obj G.op ⋙ presheafToSheaf J A

instance reductionInverseImage_leftExact [HasFiniteLimits A] [HasSheafify K A] : PreservesFiniteLimits (reductionInverseImage G J K A) := by
  haveI : PreservesFiniteLimits (sheafToPresheaf K A) := inferInstance
  haveI : PreservesFiniteLimits ((Functor.whiskeringLeft _ _ A).obj G.op) := inferInstance
  haveI : PreservesFiniteLimits (presheafToSheaf J A) := inferInstance
  letI := comp_preservesFiniteLimits ((Functor.whiskeringLeft _ _ A).obj G.op) (presheafToSheaf J A)
  exact comp_preservesFiniteLimits _ _

variable [G.IsCocontinuous J K] [∀ F : Cᵒᵖ ⥤ A, G.op.HasPointwiseRightKanExtension F]

def reductionAdjunction : reductionInverseImage G J K A ⊣ G.sheafPushforwardCocontinuous A J K := by
  let adj := (G.op.ranAdjunction A).comp (sheafificationAdjunction J A)
  exact adj.restrictFullyFaithful (fullyFaithfulSheafToPresheaf K A)
    (Functor.FullyFaithful.ofFullyFaithful (𝟭 (Sheaf J A))) (Iso.refl _) (Iso.refl _)

variable [HasSheafify K A]
def reductionSheafificationIso :
    presheafToSheaf K A ⋙ reductionInverseImage G J K A ≅
      (Functor.whiskeringLeft _ _ A).obj G.op ⋙ presheafToSheaf J A :=
  ((sheafificationAdjunction K A).comp (reductionAdjunction G J K A)).leftAdjointUniq
    ((G.op.ranAdjunction A).comp (sheafificationAdjunction J A))

def reductionConstantIso :
    constantSheaf K A ⋙ reductionInverseImage G J K A ≅ constantSheaf J A :=
  Functor.isoWhiskerLeft (Functor.const Dᵒᵖ) (reductionSheafificationIso G J K A)

end Katz.AnalyticSite
