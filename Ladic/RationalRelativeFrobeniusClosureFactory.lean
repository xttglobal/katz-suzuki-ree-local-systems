/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalRelativeFrobeniusClosure

/-! Construct the relative Frobenius extension with its restriction proof
for a specified embedding. The algebra is determined by that map. Keeping
construction and restriction together avoids unfolding a large concrete
field tower when specializing the proved generic result. -/

@[expose] public noncomputable section
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (k : Type*) [Field k] (p r : ℕ) [ExpChar k p] [PerfectRing k p]
  (Ω : Type*) [Field Ω] [ExpChar Ω p] [PerfectRing Ω p]
  (j : RatFunc k →+* Ω)
  (h : letI := j.toAlgebra
    letI : Module.IsTorsionFree (RatFunc k) Ω :=
      (Module.isTorsionFree_iff_algebraMap_injective).mpr j.injective
    IsAlgClosure (RatFunc k) Ω)

def rationalRelativeFrobeniusClosureFactory :
    {θ : Ω ≃+* Ω // ∀ x : RatFunc k,
      θ (j x) = j (rationalRelativeFrobenius k p r x)} := by
  letI := j.toAlgebra
  letI : Module.IsTorsionFree (RatFunc k) Ω :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr j.injective
  letI : IsAlgClosure (RatFunc k) Ω := h
  refine ⟨rationalRelativeFrobeniusClosureEquiv k p r Ω, ?_⟩
  intro x
  exact rationalRelativeFrobeniusClosureEquiv_restrict k p r Ω x

theorem rationalRelativeFrobeniusClosureFactory_restrict (x : RatFunc k) :
    (rationalRelativeFrobeniusClosureFactory k p r Ω j h).val (j x) =
      j (rationalRelativeFrobenius k p r x) :=
  (rationalRelativeFrobeniusClosureFactory k p r Ω j h).property x

theorem rationalRelativeFrobeniusClosureFactory_val :
    letI := j.toAlgebra
    letI : Module.IsTorsionFree (RatFunc k) Ω :=
      (Module.isTorsionFree_iff_algebraMap_injective).mpr j.injective
    letI : IsAlgClosure (RatFunc k) Ω := h
    (rationalRelativeFrobeniusClosureFactory k p r Ω j h).val =
      rationalRelativeFrobeniusClosureEquiv k p r Ω := rfl

end Ladic
