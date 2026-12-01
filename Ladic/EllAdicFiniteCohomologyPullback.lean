/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicReductionPullback
public import Ladic.EllAdicCohomologyPullback

/-! Geometric pullback on finite constant coefficient cohomology is linear, and
commutes with ell-adic and finite reductions in every degree. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]

def ellAdicFiniteCohomologyPullback (n i : ℕ) :
    Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem Y p).obj (op n)) i →+
      Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem X p).obj (op n)) i :=
  (Sheaf.H.map.{u+1,u+1} (ellAdicFiniteInverseImageMap f p n) i).comp
    (proetaleCohomologyPullback f ((ellAdicFiniteConstantSystem Y p).obj (op n)) i)

/-- Linearity uses the already defined finite scalar action, independently
of the geometric pullback. -/
def ellAdicFiniteCohomologyPullbackLinearMap (n i : ℕ) :
    Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem Y p).obj (op n)) i →ₗ[ZMod (p ^ n)]
      Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem X p).obj (op n)) i where
  __ := ellAdicFiniteCohomologyPullback f p n i
  map_smul' := ZMod.map_smul (ellAdicFiniteCohomologyPullback f p n i)

def ellAdicFiniteCohomologyPullbackPadicLinearMap (n i : ℕ) :
    Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem Y p).obj (op n)) i →ₗ[ℤ_[p]]
      Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem X p).obj (op n)) i where
  __ := ellAdicFiniteCohomologyPullback f p n i
  map_smul' a x := ZMod.map_smul (ellAdicFiniteCohomologyPullback f p n i)
    (PadicInt.toZModPow n a) x

/-- The ell-adic reduction commutes with geometric pullback. -/
theorem ellAdicCohomologyPullback_reduction (n i : ℕ)
    (x : Y.EllAdicCohomology p i) :
    Sheaf.H.map.{u+1,u+1} ((ellAdicConstantCone X p).π.app (op n)) i
        (ellAdicCohomologyPullback f p i x) =
      ellAdicFiniteCohomologyPullback f p n i
        (Sheaf.H.map.{u+1,u+1} ((ellAdicConstantCone Y p).π.app (op n)) i x) :=
  proetaleCohomologyPullback_coefficient_square f
    ((ellAdicConstantCone Y p).π.app (op n))
    ((ellAdicConstantCone X p).π.app (op n))
    (ellAdicInverseImageMap f p) (ellAdicFiniteInverseImageMap f p n)
    (ellAdicInverseImageMap_reduction f p n) i x

/-- The finite pullbacks form a morphism of the coefficient cohomology towers. -/
theorem ellAdicFiniteCohomologyPullback_transition (n i : ℕ)
    (x : Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem Y p).obj (op (n + 1))) i) :
    Sheaf.H.map.{u+1,u+1}
        ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op) i
          (ellAdicFiniteCohomologyPullback f p (n + 1) i x) =
      ellAdicFiniteCohomologyPullback f p n i
        (Sheaf.H.map.{u+1,u+1}
          ((ellAdicFiniteConstantSystem Y p).map (homOfLE (Nat.le_succ n)).op) i x) :=
  proetaleCohomologyPullback_coefficient_square f
    ((ellAdicFiniteConstantSystem Y p).map (homOfLE (Nat.le_succ n)).op)
    ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op)
    (ellAdicFiniteInverseImageMap f p (n + 1)) (ellAdicFiniteInverseImageMap f p n)
    (ellAdicFiniteInverseImageMap_transition f p n) i x

end Ladic
