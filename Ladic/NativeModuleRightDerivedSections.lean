/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeModuleHigherComparison
public import Ladic.ExtInjectiveResolutionComparison
public import Ladic.RightDerivedExactPostcomp

/-! O-module right-derived global sections are compared to underlying
abelian-sheaf cohomology in every degree. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

def nativeFreeRepresentableHomAddEquiv (U : Opens X) (M : SheafOfModules.{u} R) :
    ((nativeFreeRepresentableFunctor X R).obj U ⟶ M) ≃+
      ((SheafOfModules.toSheaf R).obj M).obj.obj (op U) where
  __ := nativeFreeRepresentableHomEquiv X R U M
  map_add' f g := rfl

def nativeModuleSectionsFunctor (U : Opens X) : SheafOfModules.{u} R ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.toSheaf R ⋙ (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat).obj (op U)

instance nativeModuleSectionsFunctor_additive (U : Opens X) :
    (nativeModuleSectionsFunctor X R U).Additive where
  map_add := by intros; rfl

def nativeRepresentableCoyonedaSectionsIso (U : Opens X) :
    preadditiveCoyoneda.obj (op ((nativeFreeRepresentableFunctor X R).obj U)) ≅
      nativeModuleSectionsFunctor X R U :=
  NatIso.ofComponents (fun M => (nativeFreeRepresentableHomAddEquiv X R U M).toAddCommGrpIso)
    (by
      intro M N f
      ext g
      exact nativeFreeRepresentableHomEquiv_comp X R U g f)

def nativeModuleRightDerivedSectionsAddEquiv (M : SheafOfModules.{u} R) (i : ℕ) :
    Sheaf.H.{u,u} ((SheafOfModules.toSheaf R).obj M) i ≃+
      (((nativeModuleSectionsFunctor X R ⊤).rightDerived i).obj M) := by
  let hT : IsTerminal (⊤ : Opens X) :=
    IsTerminal.ofUniqueHom (fun U => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
  exact (sheafCohomologyTerminalEquiv (Opens.grothendieckTopology X) hT _ i).symm.trans <|
    (nativeRepresentableCohomologyAddEquiv X R ⊤ M i).symm.trans <|
    (extRightDerivedCoyonedaAddEquiv ((nativeFreeRepresentableFunctor X R).obj ⊤) M i).trans <|
      ((rightDerivedNatIso _ (nativeRepresentableCoyonedaSectionsIso X R ⊤) i).app M).addCommGroupIsoToAddEquiv

end Ladic
