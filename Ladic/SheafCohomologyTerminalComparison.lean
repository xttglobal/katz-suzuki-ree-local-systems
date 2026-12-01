/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafCohomologyCoefficientModule

/-! The terminal-object comparison between Mathlib's two sheaf cohomology
definitions. The source objects are identified by their section
adjunctions; the comparison is precomposition on Ext. -/

@[expose] public noncomputable section
universe w v u t
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}] {T : C} (hT : IsTerminal T)

def terminalIntegerHomAddEquiv (F : Sheaf J AddCommGrpCat.{v}) :
    (((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift.{v} ℤ))) ⟶ F) ≃+
      F.obj.obj (op T) :=
  ((constantSheafAdj J AddCommGrpCat.{v} hT).homAddEquiv _ F).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv _)

theorem terminalIntegerHomAddEquiv_naturality {F G : Sheaf J AddCommGrpCat.{v}}
    (g : F ⟶ G)
    (f : (constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift.{v} ℤ)) ⟶ F) :
    terminalIntegerHomAddEquiv J hT G (f ≫ g) =
      g.hom.app (op T) (terminalIntegerHomAddEquiv J hT F f) := rfl

def terminalRepresentableHomAddEquiv (F : Sheaf J AddCommGrpCat.{v}) :
    (freeAbelianRepresentableSheaf J T ⟶ F) ≃+
      ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift.{v} ℤ)) ⟶ F) :=
  (freeAbelianRepresentableHomAddEquiv J T F).trans
    (terminalIntegerHomAddEquiv J hT F).symm

theorem terminalRepresentableHomAddEquiv_naturality {F G : Sheaf J AddCommGrpCat.{v}}
    (g : F ⟶ G) (f : freeAbelianRepresentableSheaf J T ⟶ F) :
    terminalRepresentableHomAddEquiv J hT G (f ≫ g) =
      terminalRepresentableHomAddEquiv J hT F f ≫ g := by
  apply (terminalIntegerHomAddEquiv J hT G).injective
  rw [terminalIntegerHomAddEquiv_naturality]
  change terminalIntegerHomAddEquiv J hT G
      ((terminalIntegerHomAddEquiv J hT G).symm
        (freeAbelianRepresentableHomAddEquiv J T G (f ≫ g))) =
    g.hom.app (op T) (terminalIntegerHomAddEquiv J hT F
      ((terminalIntegerHomAddEquiv J hT F).symm
        (freeAbelianRepresentableHomAddEquiv J T F f)))
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact freeAbelianRepresentableHomAddEquiv_naturality J T g f

/-- The represented free sheaf at a terminal object is the constant
integer sheaf which defines `Sheaf.H`. -/
def terminalRepresentableIntegerIso :
    freeAbelianRepresentableSheaf J T ≅
      (constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift.{v} ℤ)) where
  hom := (terminalRepresentableHomAddEquiv J hT _).symm (𝟙 _)
  inv := terminalRepresentableHomAddEquiv J hT _ (𝟙 _)
  hom_inv_id := by
    apply (terminalRepresentableHomAddEquiv J hT _).injective
    rw [terminalRepresentableHomAddEquiv_naturality, AddEquiv.apply_symm_apply,
      Category.id_comp]
  inv_hom_id := by
    have h := terminalRepresentableHomAddEquiv_naturality J hT
      ((terminalRepresentableHomAddEquiv J hT _).symm (𝟙 _)) (𝟙 _)
    rw [Category.id_comp, AddEquiv.apply_symm_apply] at h
    exact h.symm

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

def sheafCohomologyTerminalEquiv (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ) :
    F.H' n T ≃+ Sheaf.H.{w,v} F n :=
  ((extFunctor n).mapIso (terminalRepresentableIntegerIso J hT).op).app F
    |>.symm.addCommGroupIsoToAddEquiv

theorem sheafCohomologyTerminalEquiv_apply (F : Sheaf J AddCommGrpCat.{v})
    (n : ℕ) (x : F.H' n T) :
    sheafCohomologyTerminalEquiv J hT F n x =
      (Ext.mk₀ (terminalRepresentableIntegerIso J hT).inv).comp x (zero_add n) := rfl

theorem sheafCohomologyTerminalEquiv_naturality {F G : Sheaf J AddCommGrpCat.{v}}
    (g : F ⟶ G) (n : ℕ) (x : F.H' n T) :
    sheafCohomologyTerminalEquiv J hT G n
        (((Sheaf.cohomologyPresheafFunctor J n).map g).app (op T) x) =
      Sheaf.H.map g n (sheafCohomologyTerminalEquiv J hT F n x) :=
  (Ext.comp_assoc_of_third_deg_zero
    (Ext.mk₀ (terminalRepresentableIntegerIso J hT).inv) x (Ext.mk₀ g) (zero_add n)).symm

def sheafCohomologyTerminalLinearEquiv {R : Type t} [Semiring R]
    (F : Sheaf J AddCommGrpCat.{v}) (ρ : R →+* End F) (n : ℕ) :
    letI := sheafCohomologyCoefficientModule F ρ n T
    letI : Module R (Sheaf.H.{w,v} F n) :=
      additiveFunctorScalarModule (Sheaf.functorH.{w,v} J n) F ρ
    F.H' n T ≃ₗ[R] Sheaf.H.{w,v} F n :=
  letI := sheafCohomologyCoefficientModule F ρ n T
  letI : Module R (Sheaf.H.{w,v} F n) :=
    additiveFunctorScalarModule (Sheaf.functorH.{w,v} J n) F ρ
  { sheafCohomologyTerminalEquiv J hT F n with
    map_smul' r x := sheafCohomologyTerminalEquiv_naturality J hT (ρ r) n x }

end Ladic
