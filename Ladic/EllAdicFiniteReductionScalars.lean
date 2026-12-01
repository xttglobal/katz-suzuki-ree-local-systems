/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicFiniteReductionInterface
public import Mathlib.NumberTheory.Padics.RingHoms
public import Ladic.EllAdicRationalRepresentation
import Ladic.EllAdicCohomologyModule
import all Ladic.EllAdicFiniteReductionInterface
import all Ladic.EllAdicRationalRepresentation

/-! The finite coefficient scalar action and the residue-scalar law for
ell-adic reduction; no scalar action is transported via Kummer. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

@[no_expose] instance (priority := high) ellAdicFiniteHOneModule
    (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (r : ℕ) :
    Module (ZMod (p ^ r)) (ellAdicFiniteHOne X p r) :=
  ellAdicFiniteCohomologyModule X p r 1

private theorem ellAdicHOneReduction_smul_proof (X : Scheme.{u})
    (p : ℕ) [Fact p.Prime] (r : ℕ) (a : ℤ_[p]) (x : X.EllAdicCohomology p 1) :
    ellAdicHOneReduction X p r (a • x) =
      (PadicInt.toZModPow r a) • ellAdicHOneReduction X p r x :=
  ellAdicCohomology_reduction_smul X p r 1 a x

theorem ellAdicHOneReduction_smul (X : Scheme.{u})
    (p : ℕ) [Fact p.Prime] (r : ℕ) (a : ℤ_[p]) (x : X.EllAdicCohomology p 1) :
    ellAdicHOneReduction X p r (a • x) =
      (PadicInt.toZModPow r a) • ellAdicHOneReduction X p r x :=
  ellAdicHOneReduction_smul_proof X p r a x

end Ladic
