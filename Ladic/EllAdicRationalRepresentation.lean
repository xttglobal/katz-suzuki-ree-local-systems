/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Ladic.EllAdicHOneAutomorphism

/-! The geometric cohomology action and its extension from p-adic
integers to p-adic numbers. No finite-dimensionality is required. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct

/-- The scalar action, with its proof dependencies private.
Compatibility is checked in the companion module. -/
@[no_expose] instance (priority := high) ellAdicIntegralModule
    (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) :
    Module ℤ_[p] (X.EllAdicCohomology p 1) :=
  ellAdicCohomologyModule X p 1

/-- The Ext-induced pullback, on its unchanged carrier. -/
def ellAdicIntegralPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime] :
    Y.EllAdicCohomology p 1 →+ X.EllAdicCohomology p 1 :=
  ellAdicCohomologyPullback f p 1

variable (p : ℕ) [Fact p.Prime] (X : Scheme.{u})

/-- The inverse-pullback representation, with a small interface. -/
def ellAdicIntegralAutRepresentation :
    Representation ℤ_[p] (Aut X) (X.EllAdicCohomology p 1) :=
  ellAdicHOneRepresentation p X

private theorem integralAutRepresentation_apply_proof (g : Aut X)
    (x : X.EllAdicCohomology p 1) :
    ellAdicIntegralAutRepresentation p X g x =
      ellAdicIntegralPullback g.inv p x :=
  ellAdicHOneRepresentation_apply p X g x

theorem ellAdicIntegralAutRepresentation_apply (g : Aut X)
    (x : X.EllAdicCohomology p 1) :
    ellAdicIntegralAutRepresentation p X g x =
      ellAdicIntegralPullback g.inv p x :=
  integralAutRepresentation_apply_proof p X g x

/-- Scalar extension of Mathlib ell-adic H¹. -/
abbrev RationalEllAdicHOne := ℚ_[p] ⊗[ℤ_[p]] X.EllAdicCohomology p 1

@[expose] def ellAdicRationalAutRepresentation :
    Representation ℚ_[p] (Aut X) (RationalEllAdicHOne p X) :=
  (Module.End.baseChangeHom ℤ_[p] ℚ_[p] (X.EllAdicCohomology p 1)).toMonoidHom.comp
    (ellAdicIntegralAutRepresentation p X)

theorem ellAdicRationalAutRepresentation_tmul (g : Aut X)
    (a : ℚ_[p]) (x : X.EllAdicCohomology p 1) :
    ellAdicRationalAutRepresentation p X g (a ⊗ₜ[ℤ_[p]] x) =
      a ⊗ₜ[ℤ_[p]] ellAdicIntegralPullback g.inv p x :=
  (LinearMap.baseChange_tmul (ellAdicIntegralAutRepresentation p X g) a x).trans
    (congrArg (fun y => a ⊗ₜ[ℤ_[p]] y)
      (ellAdicIntegralAutRepresentation_apply p X g x))

end Ladic
