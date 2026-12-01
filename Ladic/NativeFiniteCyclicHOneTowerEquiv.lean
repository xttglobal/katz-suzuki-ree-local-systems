/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.KummerConstantCohomologyObject
import Ladic.PrimitiveRootKummerTower
import Ladic.CompatibleCyclicKummerTower
import Ladic.EllAdicFiniteConstantSystemStep

/-! A compatible family of finite cyclic H¹ equivalences acts on the
finite constant-coefficient inverse system. The scheme and target
families remain abstract across the coefficient reductions. -/
noncomputable section
universe u v
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
variable (B : ℕ → Type v) [∀ r, AddCommGroup (B r)]
variable (t : ∀ r, B (r + 1) →+ B r)
variable (e : ∀ r, proetaleConstantCyclicCohomologyGroup X (ℓ ^ r) 1 ≃+ B r)
variable (he : ∀ r x, e r (constantCyclicHOneReduction X ℓ r x) = t r (e (r + 1) x))

def nativeFiniteCyclicHOneTowerEquiv :
    finiteCoefficientCohomologyTower X ℓ 1 ≃+ compatibleSequenceSubgroup B t :=
  compatibleSequenceEquiv
    (A := fun r => proetaleConstantCyclicCohomologyGroup X (ℓ ^ r) 1)
    (B := B)
    (fun r => Sheaf.H.map
      ((ellAdicFiniteConstantSystem X ℓ).map (homOfLE (Nat.le_succ r)).op) 1)
    t e (by
      intro r x
      rw [ellAdicFiniteConstantSystem_step]
      exact he r x)

theorem nativeFiniteCyclicHOneTowerEquiv_coordinate
    (x : finiteCoefficientCohomologyTower X ℓ 1) (r : ℕ) :
    (nativeFiniteCyclicHOneTowerEquiv X ℓ B t e he x).val r = e r (x.val r) := rfl

end Ladic
