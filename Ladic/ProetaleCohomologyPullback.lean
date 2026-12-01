/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleAbInverseImage
public import Ladic.CoefficientGlobalSections
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! Cross-site cohomological pullback: map Ext by the exact abelian
inverse image, then use its canonical constant-sheaf comparison. The map
is independent of Picard groups and of the classification of torsors. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Pullback of the terminal site object is terminal. -/
def proetaleBaseChangeIdentityIsTerminal :
    IsTerminal ((proetaleBaseChange f).obj (ProEt.mk (𝟙 Y))) :=
  (proetaleIdentityIsTerminal Y).isTerminalObj (proetaleBaseChange f) _

/-- Canonical constant-sheaf comparison, obtained from the adjunctions
and preservation of the terminal site object. -/
def proetaleAbInverseImageConstantIso :
    constantSheaf (ProEt.topology Y) Ab.{u+1} ⋙ proetaleAbInverseImage f ≅
      constantSheaf (ProEt.topology X) Ab.{u+1} :=
  Adjunction.leftAdjointUniq
    ((constantSheafAdj (ProEt.topology Y) Ab.{u+1} (proetaleIdentityIsTerminal Y)).comp
      (proetaleAbInverseImageAdjunction f))
    (constantSheafAdj (ProEt.topology X) Ab.{u+1} (proetaleBaseChangeIdentityIsTerminal f))

/-- In particular, the original constant integer object defining H is
carried to the original constant integer object on the target site. -/
def proetaleAbInverseImageIntegerIso :
    (proetaleAbInverseImage f).obj
        ((constantSheaf (ProEt.topology Y) Ab.{u+1}).obj
          (AddCommGrpCat.of (ULift.{u+1} ℤ))) ≅
      (constantSheaf (ProEt.topology X) Ab.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} ℤ)) :=
  (proetaleAbInverseImageConstantIso f).app _

/-- Pullback in every degree of the Ext-defined sheaf cohomology. The
coefficient sheaf is the inverse image, not a transported Picard or
torsor-class definition. -/
def proetaleCohomologyPullback
    (A : Sheaf (ProEt.topology Y) Ab.{u+1}) (n : ℕ) :
    Sheaf.H.{u+1,u+1} A n →+
      Sheaf.H.{u+1,u+1} ((proetaleAbInverseImage f).obj A) n :=
  ((Ext.mk₀ (proetaleAbInverseImageIntegerIso f).inv).precomp
    ((proetaleAbInverseImage f).obj A) (zero_add n)).comp
      ((proetaleAbInverseImage f).mapExtAddHom _ A n)

/-- The construction maps Ext classes and then precomposes with the
inverse of the canonical constant-integer comparison. -/
theorem proetaleCohomologyPullback_apply
    (A : Sheaf (ProEt.topology Y) Ab.{u+1}) (n : ℕ) (x : Sheaf.H.{u+1,u+1} A n) :
    proetaleCohomologyPullback f A n x =
      (Ext.mk₀ (proetaleAbInverseImageIntegerIso f).inv).comp
        (x.mapExactFunctor (proetaleAbInverseImage f)) (zero_add n) := rfl

end Ladic
