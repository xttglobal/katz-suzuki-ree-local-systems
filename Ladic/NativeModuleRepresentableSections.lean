/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! Free represented module sheaves represent sections and their
open-inclusion maps are monic. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

def nativeFreeRepresentableFunctor : Opens X ⥤ SheafOfModules.{u} R :=
  yoneda ⋙ PresheafOfModules.free R.obj ⋙ PresheafOfModules.sheafification (𝟙 R.obj)

def nativeFreeRepresentableHomEquiv (U : Opens X) (M : SheafOfModules.{u} R) :
    ((nativeFreeRepresentableFunctor X R).obj U ⟶ M) ≃ M.val.obj (op U) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ M |>.trans
    PresheafOfModules.freeYonedaEquiv

theorem nativeFreeRepresentable_mono {U V : Opens X} (i : U ⟶ V) :
    Mono ((nativeFreeRepresentableFunctor X R).map i) := by
  let f := (PresheafOfModules.free R.obj).map (yoneda.map i)
  letI : Mono f := PresheafOfModules.mono_of_injective (fun {W} => by
    change Function.Injective (Finsupp.mapDomain ((yoneda.map i).app W))
    apply Finsupp.mapDomain_injective
    intro a b _
    change W.unop ⟶ U at a b
    exact Subsingleton.elim a b)
  change Mono ((PresheafOfModules.sheafification (𝟙 R.obj)).map f)
  infer_instance

theorem nativeFreeRepresentableHomEquiv_restrict {U V : Opens X} (i : U ⟶ V)
    (M : SheafOfModules.{u} R) (f : (nativeFreeRepresentableFunctor X R).obj V ⟶ M) :
    nativeFreeRepresentableHomEquiv X R U M
      ((nativeFreeRepresentableFunctor X R).map i ≫ f) =
      M.val.map i.op (nativeFreeRepresentableHomEquiv X R V M f) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  let g := adj.homEquiv _ M f
  let P := (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).obj M
  have h₁ := adj.homEquiv_naturality_left
    ((PresheafOfModules.free R.obj).map (yoneda.map i)) f
  have h₂ := (PresheafOfModules.freeAdjunction R.obj).homEquiv_naturality_left
    (yoneda.map i) g
  calc
    _ = PresheafOfModules.freeYonedaEquiv
        ((PresheafOfModules.free R.obj).map (yoneda.map i) ≫ g) :=
      congrArg (PresheafOfModules.freeYonedaEquiv (M := P) (X := U)) h₁
    _ = yonedaEquiv (yoneda.map i ≫ PresheafOfModules.freeHomEquiv g) :=
      congrArg yonedaEquiv h₂
    _ = _ := (yonedaEquiv_naturality _ i).symm

end Ladic
