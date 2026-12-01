/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineNativePicardClassification

/-! Singleton local bases of the tilde sheaf imply invertibility of its
original algebraic module. -/
@[expose] public noncomputable section
universe u
namespace Ladic
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeAffineModule_invertible (R : Type u) [CommRing R]
    (M : ModuleCat.{u} R)
    (hq : ∃ q : (tilde (R := CommRingCat.of R) M).LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ ∀ i, (q.generators i).I = PUnit.{u+1}) :
    Module.Invertible R M := by
  obtain ⟨q, hq, hI⟩ := hq
  obtain ⟨p, ⟨e⟩, _⟩ := nativeAffineLine_existsUnique_picard R
    (tilde (R := CommRingCat.of R) M) q hq hI
  exact Module.Invertible.congr
    ((tilde.fullyFaithfulFunctor (R := CommRingCat.of R)).preimageIso e).toLinearEquiv
end Ladic
