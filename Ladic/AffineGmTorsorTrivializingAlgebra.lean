/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.AffineGmTorsorDifference

/-! A small interface for a faithfully-flat ind-etale algebra carrying a
section of the given structural multiplicative-group torsor. The
construction of a trivializing algebra is kept in a separate module. -/

@[expose] public section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

/-- Algebraic trivialization data for a pro-etale Gm torsor. The point
belongs to the original torsor on the relative spectrum. -/
structure AffineGmTorsorTrivializingAlgebra (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))) where
  carrier : Type u
  [commRing : CommRing carrier]
  [algebra : Algebra R carrier]
  isIndEtale : IsIndEtale R carrier
  [faithfullyFlat : Module.FaithfullyFlat R carrier]
  sectionPoint : (affineGmTorsorSections R P).obj
    ⟨CommAlgCat.of R carrier, isIndEtale⟩

attribute [instance] AffineGmTorsorTrivializingAlgebra.commRing
  AffineGmTorsorTrivializingAlgebra.algebra
  AffineGmTorsorTrivializingAlgebra.faithfullyFlat

end Ladic
