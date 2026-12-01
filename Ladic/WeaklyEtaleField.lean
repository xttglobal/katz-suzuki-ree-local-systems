/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleDescent
public import Ladic.WeaklyEtaleAlgebra
public import Ladic.SeparableIndEtale
public import Ladic.IndEtaleWeaklyEtale
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- A weakly étale field extension is separable algebraic, without a
finite-generation assumption. Stacks, Tag 092P. -/
theorem weaklyEtaleField_isSeparable [Algebra.WeaklyEtale K L] :
    Algebra.IsSeparable K L := by
  constructor
  intro x
  let E := IntermediateField.adjoin K ({x} : Set L)
  haveI : Module.FaithfullyFlat E L := Module.FaithfullyFlat.of_flat_of_isLocalHom
  haveI : Algebra.WeaklyEtale K E := weaklyEtale_of_faithfullyFlat K E L
  haveI : Algebra.EssFiniteType K E := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton x))
  haveI : Algebra.FormallyUnramified K E := weaklyEtale_formallyUnramified K E
  haveI : Algebra.IsSeparable K E := Algebra.FormallyUnramified.isSeparable K E
  let a : E := ⟨x, IntermediateField.subset_adjoin K _ (Set.mem_singleton x)⟩
  exact IsSeparable.map E.val Subtype.val_injective (Algebra.IsSeparable.isSeparable K a)

/-- Over fields, weak étaleness is exactly separable algebraicity. -/
theorem weaklyEtaleField_iff_isSeparable :
    Algebra.WeaklyEtale K L ↔ Algebra.IsSeparable K L := by
  constructor
  · intro h
    exact weaklyEtaleField_isSeparable K L
  · intro h
    exact indEtale_weaklyEtale K L (separableField_isIndEtale K L)

/-- A weakly étale field extension has a filtered étale presentation. -/
theorem weaklyEtaleField_isIndEtale [Algebra.WeaklyEtale K L] : IsIndEtale K L := by
  haveI := weaklyEtaleField_isSeparable K L
  exact separableField_isIndEtale K L

/-- A weakly étale field extension of a separably closed field is trivial. -/
theorem sepClosed_weaklyEtaleField_bijective [IsSepClosed K] [Algebra.WeaklyEtale K L] :
    Function.Bijective (algebraMap K L) := by
  haveI := weaklyEtaleField_isSeparable K L
  exact IsSepClosed.algebraMap_bijective K L

end Ladic
