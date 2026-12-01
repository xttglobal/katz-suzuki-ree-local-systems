/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCohomologyPullback

/-! Naturality in coefficients for the Ext-defined cross-site pullback, in
every degree. In particular, a square of coefficient morphisms induces a
commuting square on the original sheaf cohomology groups. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem proetaleCohomologyPullback_naturality
    {A B : Sheaf (ProEt.topology Y) Ab.{u+1}} (a : A ⟶ B)
    (n : ℕ) (x : Sheaf.H.{u+1,u+1} A n) :
    Sheaf.H.map ((proetaleAbInverseImage f).map a) n
        (proetaleCohomologyPullback f A n x) =
      proetaleCohomologyPullback f B n (Sheaf.H.map a n x) := by
  simp only [Sheaf.H.map_apply, proetaleCohomologyPullback_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

theorem proetaleCohomologyPullback_coefficient_square
    {A B : Sheaf (ProEt.topology Y) Ab.{u+1}}
    {A' B' : Sheaf (ProEt.topology X) Ab.{u+1}}
    (a : A ⟶ B) (b : A' ⟶ B')
    (cA : (proetaleAbInverseImage f).obj A ⟶ A')
    (cB : (proetaleAbInverseImage f).obj B ⟶ B')
    (h : (proetaleAbInverseImage f).map a ≫ cB = cA ≫ b)
    (n : ℕ) (x : Sheaf.H.{u+1,u+1} A n) :
    Sheaf.H.map b n (Sheaf.H.map cA n (proetaleCohomologyPullback f A n x)) =
      Sheaf.H.map cB n (proetaleCohomologyPullback f B n (Sheaf.H.map a n x)) := by
  rw [← Sheaf.H.map_comp_apply, ← h, Sheaf.H.map_comp_apply,
    proetaleCohomologyPullback_naturality]

end Ladic
