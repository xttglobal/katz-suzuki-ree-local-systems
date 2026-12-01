/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FlatDiagonalAlgebraTransfer
public import Ladic.PureIdealsReducedLocal
public import Ladic.IndEtaleWeaklyEtale

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
  [Algebra.WeaklyEtale R B]

/-- A weakly étale algebra over an absolutely flat ring has every ideal pure. -/
theorem weaklyEtale_pure_of_absolutelyFlat
    (hR : ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Flat R M)
    (I : Ideal B) : I.Pure := by
  haveI := hR (B ⧸ I)
  exact flat_algebra_of_flat_diagonal R B (B ⧸ I)
    (Algebra.WeaklyEtale.flat_lmul' R B)

/-- Weakly étale algebras preserve absolute flatness; in particular this
applies to the ind-étale algebras. -/
theorem weaklyEtale_flat_of_absolutelyFlat
    (hR : ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Flat R M)
    (M : Type*) [AddCommGroup M] [Module B M] : Module.Flat B M :=
  flat_of_pure_ideals B M (weaklyEtale_pure_of_absolutelyFlat R B hR)

end Ladic
