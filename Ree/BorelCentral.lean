/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BorelGroup

@[expose] public noncomputable section

namespace Ree

open ThreeGroup

/-- Central wild translations as a homomorphism into the Borel. -/
def borelCentral (n : ℕ) : Multiplicative (ReeField n) →* BorelGroup n :=
  (borelWild n).comp
    { toFun := fun c => central c.toAdd
      map_one' := rfl
      map_mul' c d := (central_mul c.toAdd d.toAdd).symm }

@[simp] theorem borelCentral_apply (n : ℕ) (c : Multiplicative (ReeField n)) :
    borelCentral n c = borelWild n (central c.toAdd) := rfl

end Ree
