/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Ring.FinitePresentation

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A finitely presented algebra is a finitely presentable categorical object. -/
instance commAlg_isFinitelyPresentable (R : Type u) [CommRing R]
    (A : CommAlgCat.{u} R) [Algebra.FinitePresentation R A] : IsFinitelyPresentable.{u} A := by
  let E := commAlgCatEquivUnder (CommRingCat.of R)
  haveI : IsFinitelyPresentable.{u} (E.functor.obj A) :=
    CommRingCat.isFinitelyPresentable_under (CommRingCat.of R) (E.functor.obj A) (by
      change (algebraMap R A).FinitePresentation
      exact RingHom.finitePresentation_algebraMap.mpr inferInstance)
  letI : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  exact (isCardinalPresentable_iff_of_isEquivalence A Cardinal.aleph0.{u} E.functor).mp
    inferInstance

end Ladic
