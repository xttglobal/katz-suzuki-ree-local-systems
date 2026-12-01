/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SliceModuleSumAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-! Sheafification of the all-arrow slice extension. The restriction
functor preserves injective objects because this constructed left
adjoint preserves monomorphisms. There is no subterminal or finite fiber
assumption and no supplied injective-preservation hypothesis.
-/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory
universe u v w r
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (U : C) (S : Sheaf J RingCat.{r})
  [HasSheafify J Ab.{max v w}] [J.WEqualsLocallyBijective Ab.{max v w}]

def sliceModuleSumSheafFunctor :
    SheafOfModules.{max v w} (S.over U) ⥤ SheafOfModules.{max v w} S :=
  SheafOfModules.forget (S.over U) ⋙ sliceModuleSumFunctor U S.obj ⋙
    PresheafOfModules.sheafification (R := S) (𝟙 S.obj)

def sliceModuleSumSheafAdjunction :
    sliceModuleSumSheafFunctor U S ⊣ SheafOfModules.overFunctor S U :=
  ((sliceModuleSumPresheafAdjunction U S.obj).comp
    (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj))).restrictFullyFaithful
      (SheafOfModules.fullyFaithfulForget (S.over U)) (Functor.FullyFaithful.id _)
        (Iso.refl _) (Iso.refl _)

instance sliceModuleSumSheafFunctor_isLeftAdjoint :
    (sliceModuleSumSheafFunctor U S).IsLeftAdjoint :=
  (sliceModuleSumSheafAdjunction U S).isLeftAdjoint

instance sliceModuleSumSheafFunctor_preservesMonomorphisms :
    (sliceModuleSumSheafFunctor U S).PreservesMonomorphisms := by
  unfold sliceModuleSumSheafFunctor
  letI : (SheafOfModules.forget.{max v w} (S.over U)).PreservesMonomorphisms := by
    infer_instance
  letI : (sliceModuleSumFunctor U S.obj).PreservesMonomorphisms :=
    sliceModuleSumFunctor_preservesMonomorphisms U S.obj
  letI : (PresheafOfModules.sheafification.{max v w}
      (R := S) (𝟙 S.obj)).PreservesMonomorphisms := by
    letI : Limits.PreservesFiniteLimits (PresheafOfModules.sheafification.{max v w}
        (R := S) (𝟙 S.obj)) := inferInstance
    infer_instance
  infer_instance

instance sliceModuleRestriction_preservesInjectiveObjects :
    (SheafOfModules.overFunctor.{max v w} S U).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (sliceModuleSumSheafAdjunction U S)

end Ladic
