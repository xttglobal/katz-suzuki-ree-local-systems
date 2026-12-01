/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.PicardGroup

/-! The class-group/Picard isomorphism on an invertible fractional
ideal, exposing its submodule representative. -/
noncomputable section
namespace Ladic
open scoped nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (R : Type*) [CommRing R] [IsDomain R]

theorem classGroupEquivPic_fractionalRepresentative
    (I : (FractionalIdeal R⁰ (FractionRing R))ˣ) :
    ClassGroup.equivPic R (ClassGroup.mk (FractionRing R) I) =
      Submodule.unitsToPic R (FractionRing R)
        (FractionalIdeal.unitsMulEquivSubmodule I) := by
  rw [← ClassGroup.Quot_mk_eq_mk]
  rfl

end Ladic
