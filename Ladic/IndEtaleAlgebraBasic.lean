/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtale
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! The category of ind-etale algebras, independent of construction of its
neighborhood coreflection. The original public names are preserved. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
variable (R : Type u) [CommRing R]

/-- The full subcategory of filtered colimits of étale algebras. -/
abbrev IndEtaleAlgebra := ObjectProperty.FullSubcategory
  (fun A : CommAlgCat.{u} R => IsIndEtale R A)

abbrev indEtaleAlgebraInclusion : IndEtaleAlgebra R ⥤ CommAlgCat.{u} R :=
  ObjectProperty.ι (fun A : CommAlgCat.{u} R => IsIndEtale R A)

end Ladic
