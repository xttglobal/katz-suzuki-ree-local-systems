/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicFiniteReductionInterface
public import Ladic.AdditiveTorsionTower
import Ladic.CompatibleCyclicKummerTower

public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

def ellAdicFiniteHOneTransition (X : Scheme.{u}) (p r : ℕ) :
    ellAdicFiniteHOne X p (r + 1) →+ ellAdicFiniteHOne X p r :=
  constantCyclicHOneReduction X p r

abbrev ellAdicFiniteHOneLimit (X : Scheme.{u}) (p : ℕ) :=
  compatibleSequenceSubgroup (ellAdicFiniteHOne X p) (ellAdicFiniteHOneTransition X p)

end Ladic
