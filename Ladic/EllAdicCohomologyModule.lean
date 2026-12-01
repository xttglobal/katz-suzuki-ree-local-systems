/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicScalarAction

/-! A p-adic module structure on the Mathlib cohomology, induced by the
scalar endomorphisms of its coefficient sheaf. -/

@[expose] public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

instance ellAdicCohomologyModule (i : ℕ) : Module ℤ_[p] (X.EllAdicCohomology p i) :=
  additiveFunctorScalarModule (Sheaf.functorH.{u + 1, u + 1} (ProEt.topology X) i)
    _ (ellAdicCoefficientScalarAction X p)

instance ellAdicFiniteCohomologyModule (n i : ℕ) :
    Module (ZMod (p ^ n))
      (Sheaf.H.{u + 1, u + 1} ((ellAdicFiniteConstantSystem X p).obj (op n)) i) :=
  additiveFunctorScalarModule (Sheaf.functorH.{u + 1, u + 1} (ProEt.topology X) i)
    _ (ellAdicFiniteCoefficientScalarAction X p n)

instance ellAdicFiniteCohomologyPadicModule (n i : ℕ) :
    Module ℤ_[p]
      (Sheaf.H.{u + 1, u + 1} ((ellAdicFiniteConstantSystem X p).obj (op n)) i) :=
  Module.compHom _ (PadicInt.toZModPow n)

theorem ellAdicCohomology_smul (i : ℕ) (a : ℤ_[p]) (x : X.EllAdicCohomology p i) :
    a • x = Sheaf.H.map.{u + 1, u + 1} (ellAdicCoefficientScalarAction X p a) i x := rfl

theorem ellAdicFiniteCohomology_padic_smul (n i : ℕ) (a : ℤ_[p])
    (x : Sheaf.H.{u + 1, u + 1} ((ellAdicFiniteConstantSystem X p).obj (op n)) i) :
    a • x = (PadicInt.toZModPow n a) • x := rfl

theorem ellAdicCohomology_reduction_smul (n i : ℕ) (a : ℤ_[p])
    (x : X.EllAdicCohomology p i) :
    Sheaf.H.map.{u + 1, u + 1} ((ellAdicConstantCone X p).π.app (op n)) i (a • x) =
      (PadicInt.toZModPow n a) •
        Sheaf.H.map.{u + 1, u + 1} ((ellAdicConstantCone X p).π.app (op n)) i x :=
  additiveFunctorScalarModule_map_smul
    (Sheaf.functorH.{u + 1, u + 1} (ProEt.topology X) i)
    (ellAdicCoefficientScalarAction X p)
    ((ellAdicFiniteCoefficientScalarAction X p n).comp (PadicInt.toZModPow n))
    ((ellAdicConstantCone X p).π.app (op n))
    (ellAdicCoefficientScalarAction_reduction X p n) a x

theorem ellAdicFiniteCohomology_transition_smul (n i : ℕ) (a : ℤ_[p])
    (x : Sheaf.H.{u + 1, u + 1} ((ellAdicFiniteConstantSystem X p).obj (op (n + 1))) i) :
    Sheaf.H.map.{u + 1, u + 1}
        ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op) i (a • x) =
      a • Sheaf.H.map.{u + 1, u + 1}
        ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op) i x :=
  additiveFunctorScalarModule_map_smul
    (Sheaf.functorH.{u + 1, u + 1} (ProEt.topology X) i)
    ((ellAdicFiniteCoefficientScalarAction X p (n + 1)).comp (PadicInt.toZModPow (n + 1)))
    ((ellAdicFiniteCoefficientScalarAction X p n).comp (PadicInt.toZModPow n))
    ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op)
    (ellAdicFiniteCoefficientScalarAction_transition X p n) a x

end Ladic
