/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Category.Ring.Limits

/-! The additive sheaf underlying the Zariski structure sheaf. Its
cohomology is Mathlib's Ext-defined sheaf cohomology. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace

def structuralAdditiveSheaf (X : Scheme.{u}) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (sheafCompose (Opens.grothendieckTopology X)
    (forget₂ RingCat.{u} AddCommGrpCat.{u})).obj X.ringCatSheaf

end Ladic
