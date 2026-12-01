/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Algebra.Category.Grp.Basic

@[expose] public noncomputable section
universe u
namespace Ladic

/-- The usual noncanonical cyclic coordinate on roots of unity. The
primitive root exists because the base is separably closed and n is a unit. -/
def zmodRootsOfUnityAddEquiv (K : Type u) [Field K] [IsSepClosed K]
    (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : K)) :
    ZMod n ≃+ Additive (rootsOfUnity n K) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  letI : NeZero (n : K) := ⟨hnUnit.ne_zero⟩
  let ζ := (HasEnoughRootsOfUnity.exists_primitiveRoot K n).choose
  have hζ : IsPrimitiveRoot ζ n :=
    (HasEnoughRootsOfUnity.exists_primitiveRoot K n).choose_spec
  have hunit := hζ.isUnit_unit (NeZero.ne n)
  exact hunit.zmodEquivZPowers.trans (MulEquiv.subgroupCongr hunit.zpowers_eq).toAdditive

/-- Cyclic coefficients in precisely the universe of pro-etale
abelian-sheaf cohomology. -/
def liftedZmodRootsOfUnityAddEquiv (K : Type u) [Field K] [IsSepClosed K]
    (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : K)) :
    ULift.{u + 1} (ZMod n) ≃+ ULift.{u + 1} (Additive (rootsOfUnity n K)) where
  toFun a := ULift.up (zmodRootsOfUnityAddEquiv K n hn hnUnit a.down)
  invFun a := ULift.up ((zmodRootsOfUnityAddEquiv K n hn hnUnit).symm a.down)
  left_inv a := congrArg ULift.up ((zmodRootsOfUnityAddEquiv K n hn hnUnit).symm_apply_apply a.down)
  right_inv a := congrArg ULift.up ((zmodRootsOfUnityAddEquiv K n hn hnUnit).apply_symm_apply a.down)
  map_add' a b := congrArg ULift.up ((zmodRootsOfUnityAddEquiv K n hn hnUnit).map_add a.down b.down)

end Ladic
