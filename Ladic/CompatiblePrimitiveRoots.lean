/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerRootsCyclicCoefficients

/-! Compatible primitive roots, including the transition maps between finite
cyclic coefficient groups. This is the classical choice needed for a Tate
twist trivialization over a separably closed field. -/

@[expose] public noncomputable section
universe u
namespace Ladic
variable (K : Type u) [Field K] [IsSepClosed K]
  (ℓ : ℕ) (hℓ : 0 < ℓ) (hunit : IsUnit (ℓ : K))

include hℓ hunit in
private theorem exists_primitive_unit (r : ℕ) :
    ∃ ζ : Kˣ, IsPrimitiveRoot ζ (ℓ ^ r) := by
  letI : NeZero (ℓ : K) := ⟨hunit.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (ℓ ^ r)
  exact ⟨(hζ.isUnit (pow_ne_zero r (Nat.ne_of_gt hℓ))).unit,
    hζ.isUnit_unit (pow_ne_zero r (Nat.ne_of_gt hℓ))⟩

include hℓ hunit in
/-- A specified primitive root at one level has a primitive lift at the
next level. The exponent ℓ need only be positive and invertible. -/
theorem primitiveRoot_exists_compatible_lift (r : ℕ) (ζ : Kˣ)
    (hζ : IsPrimitiveRoot ζ (ℓ ^ r)) :
    ∃ η : Kˣ, IsPrimitiveRoot η (ℓ ^ (r + 1)) ∧ η ^ ℓ = ζ := by
  obtain ⟨η, hη⟩ := exists_primitive_unit K ℓ hℓ hunit (r + 1)
  cases r with
  | zero =>
      refine ⟨η, hη, ?_⟩
      have hz : ζ = 1 := by simpa using hζ.pow_eq_one
      simpa [hz] using hη.pow_eq_one
  | succ r =>
      letI : NeZero (ℓ ^ (r + 1)) := ⟨pow_ne_zero _ (Nat.ne_of_gt hℓ)⟩
      have hp : IsPrimitiveRoot (η ^ ℓ) (ℓ ^ (r + 1)) :=
        hη.pow (pow_pos hℓ _) (pow_succ' ℓ (r + 1))
      obtain ⟨i, _, hi, he⟩ := hp.isPrimitiveRoot_iff'.mp hζ
      have hi' : i.Coprime ℓ := (Nat.coprime_pow_right_iff (Nat.succ_pos r) i ℓ).mp hi
      refine ⟨η ^ i, hη.pow_of_coprime i (hi'.pow_right _), ?_⟩
      exact (pow_right_comm η i ℓ).trans he

/-- A compatible sequence, rather than independent choices at each finite
level. -/
def primitiveRootTower : (r : ℕ) → {ζ : Kˣ // IsPrimitiveRoot ζ (ℓ ^ r)}
  | 0 => ⟨1, by simpa using (IsPrimitiveRoot.one : IsPrimitiveRoot (1 : Kˣ) 1)⟩
  | r + 1 =>
      let z := primitiveRootTower r
      let h := primitiveRoot_exists_compatible_lift K ℓ hℓ hunit r z.1 z.2
      ⟨h.choose, h.choose_spec.1⟩

theorem primitiveRootTower_compatible (r : ℕ) :
    (primitiveRootTower K ℓ hℓ hunit (r + 1)).1 ^ ℓ =
      (primitiveRootTower K ℓ hℓ hunit r).1 :=
  (primitiveRoot_exists_compatible_lift K ℓ hℓ hunit r
    (primitiveRootTower K ℓ hℓ hunit r).1
    (primitiveRootTower K ℓ hℓ hunit r).2).choose_spec.2

/-- The cyclic coordinate at each level uses the compatible generator. -/
def compatibleRootCoordinate (r : ℕ) :
    ZMod (ℓ ^ r) ≃+ Additive (rootsOfUnity (ℓ ^ r) K) :=
  letI : NeZero (ℓ ^ r) := ⟨pow_ne_zero _ (Nat.ne_of_gt hℓ)⟩
  let z := primitiveRootTower K ℓ hℓ hunit r
  z.2.zmodEquivZPowers.trans (MulEquiv.subgroupCongr z.2.zpowers_eq).toAdditive

theorem compatibleRootCoordinate_natCast (r i : ℕ) :
    ((compatibleRootCoordinate K ℓ hℓ hunit r (i : ZMod (ℓ ^ r))).toMul : Kˣ) =
      (primitiveRootTower K ℓ hℓ hunit r).1 ^ i := by
  simp [compatibleRootCoordinate, IsPrimitiveRoot.zmodEquivZPowers_apply_coe_nat]

/-- The root-group transition is raising to the ℓ-th power. -/
def rootPowerTransition (r : ℕ) :
    rootsOfUnity (ℓ ^ (r + 1)) K →* rootsOfUnity (ℓ ^ r) K where
  toFun x := ⟨x.1 ^ ℓ, by
    change (x.1 ^ ℓ) ^ (ℓ ^ r) = 1
    rw [← pow_mul, ← pow_succ']
    exact x.2⟩
  map_one' := by apply Subtype.ext; exact one_pow ℓ
  map_mul' x y := by apply Subtype.ext; exact mul_pow x.1 y.1 ℓ

/-- Reduction of cyclic coordinates agrees with the root power transition,
so the finite-level trivializations form a compatible coefficient system. -/
theorem compatibleRootCoordinate_transition (r : ℕ) (a : ZMod (ℓ ^ (r + 1))) :
    rootPowerTransition K ℓ r
      (compatibleRootCoordinate K ℓ hℓ hunit (r + 1) a).toMul =
    (compatibleRootCoordinate K ℓ hℓ hunit r
      (ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) (ZMod (ℓ ^ r)) a)).toMul := by
  letI : NeZero (ℓ ^ (r + 1)) := ⟨pow_ne_zero _ (Nat.ne_of_gt hℓ)⟩
  obtain ⟨i, rfl⟩ := ZMod.natCast_zmod_surjective a
  have hc : ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _)
      (ZMod (ℓ ^ r)) (i : ZMod (ℓ ^ (r + 1))) = (i : ZMod (ℓ ^ r)) :=
    map_natCast _ i
  apply Subtype.ext
  change ((compatibleRootCoordinate K ℓ hℓ hunit (r + 1) (i : ZMod _)).toMul : Kˣ) ^ ℓ = _
  rw [hc, compatibleRootCoordinate_natCast, compatibleRootCoordinate_natCast,
    pow_right_comm, primitiveRootTower_compatible]

end Ladic
