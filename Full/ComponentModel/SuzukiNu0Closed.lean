/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiAssemblyNu
import Full.ComponentModel.SuzukiNuBundle

/-! # The Suzuki `ν₀` input of the assembly, discharged

`SuzukiNu0Properties` (the generic `ν₀` from the leaf curve onto the closed-fibre model is
integral, universally injective and surjective) is a theorem: the instances of
`SuzukiNuBundle.lean`. -/

noncomputable section
namespace Suzuki.ComponentModel.Assembly
open Suzuki Polynomial Katz.ComponentModel

theorem suzukiNu0Properties : SuzukiNu0Properties := by
  intro K _ _ n a ha F₀ hF₀ G hG m hm hFd M hM G' hGc
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end Suzuki.ComponentModel.Assembly

#print axioms Suzuki.ComponentModel.Assembly.suzukiNu0Properties
