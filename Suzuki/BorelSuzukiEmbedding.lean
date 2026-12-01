/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.SuzukiMatrixGroup
public import Suzuki.BorelGroup

@[expose] public section

/-! The Borel group of the local tower is the Borel subgroup of `Sz(q)`.

`BorelGroup n = P ⋊ F_q^*` is constructed in `BorelGroup.lean` from the
Suzuki 2-group of `Suzuki.TwoGroup` and the tame scaling `(a,b) ↦ (t a,
t^(h+1) b)`. Here it is embedded in `GL₄(F_q)` so that `P` lands in Suzuki's
unipotent family and the tame torus in Suzuki's diagonal torus; the whole
image lies in `SuzukiSimpleGroup n`.

This identifies the abstract group already proved to be the Galois group
of the tower with an explicit subgroup of `Sz(q)`. The identification of
the Borel group with geometric inertia, and Gross's torsor, are treated
elsewhere.
-/

namespace Suzuki

open Matrix

variable {n : ℕ}

/-- The tame torus in the normalization of the repository's Borel group: `t`
scales the tower by `(a,b) ↦ (t a, t^(h+1) b)`, which is conjugation by
`M((t^h)⁻¹)`. -/
noncomputable def suzukiTameHom (n : ℕ) : (SuzukiField n)ˣ →* GL (Fin 4) (SuzukiField n) where
  toFun t := suzukiTorusHom n (t ^ h n)⁻¹
  map_one' := by simp
  map_mul' s t := by rw [mul_pow, mul_inv, map_mul]

theorem suzukiTameHom_apply (t : (SuzukiField n)ˣ) :
    suzukiTameHom n t = suzukiTorus n (t ^ h n)⁻¹ := rfl

/-- The tame torus conjugates the embedded Suzuki 2-group by exactly the
repository's scaling action. -/
theorem suzukiTameHom_conj (t : (SuzukiField n)ˣ) (g : TwoGroup n (SuzukiField n)) :
    twoGroupToGL n (TwoGroup.scaleAut t g) =
      suzukiTameHom n t * twoGroupToGL n g * (suzukiTameHom n t)⁻¹ := by
  refine Units.ext ?_
  have hconj := suzukiTorusMatrix_conj (t ^ h n)⁻¹ (g.a ^ h n) g.b
  have hinv : ((↑((t ^ h n)⁻¹)⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) =
      (t : SuzukiField n) ^ h n := by
    rw [inv_inv]
    push_cast
    ring
  rw [hinv] at hconj
  show suzukiUnipotentMatrix n ((TwoGroup.scaleAut t g).a ^ h n) (TwoGroup.scaleAut t g).b =
    suzukiTorusMatrix n (t ^ h n)⁻¹ * suzukiUnipotentMatrix n (g.a ^ h n) g.b *
      suzukiTorusMatrix n ((t ^ h n)⁻¹)⁻¹
  have hexp : (t : SuzukiField n) ^ (h n * (suzukiTheta n + 1)) =
      (t : SuzukiField n) ^ (h n + 1) := by
    rw [show h n * (suzukiTheta n + 1) = q n + h n from by rw [suzukiTheta, q_eq]; ring,
      pow_add, suzukiField_pow_card, pow_succ, mul_comm]
  rw [hconj, TwoGroup.scaleAut_a, TwoGroup.scaleAut_b, mul_pow, ← pow_mul, hexp]

/-- **The Borel group of the local tower embeds in `GL₄(F_q)`.** -/
noncomputable def borelToGL (n : ℕ) : BorelGroup n →* GL (Fin 4) (SuzukiField n) :=
  SemidirectProduct.lift (twoGroupToGL n) (suzukiTameHom n) (by
    intro t
    refine MonoidHom.ext fun g => ?_
    simp only [MulAut.conj_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    exact suzukiTameHom_conj t g)

theorem borelToGL_inl (g : TwoGroup n (SuzukiField n)) :
    borelToGL n (SemidirectProduct.inl g) = twoGroupToGL n g :=
  SemidirectProduct.lift_inl _ _ _ g

theorem borelToGL_inr (t : (SuzukiField n)ˣ) :
    borelToGL n (SemidirectProduct.inr t) = suzukiTameHom n t :=
  SemidirectProduct.lift_inr _ _ _ t

/-- The image of the Borel group lies in `Sz(q)`. -/
theorem borelToGL_mem (b : BorelGroup n) : borelToGL n b ∈ SuzukiSimpleGroup n := by
  have hb : b = SemidirectProduct.inl b.left * SemidirectProduct.inr b.right :=
    (SemidirectProduct.inl_left_mul_inr_right b).symm
  rw [hb, map_mul, borelToGL_inl, borelToGL_inr, suzukiTameHom_apply]
  exact Subgroup.mul_mem _ (twoGroupToGL_mem n _) (suzukiTorus_mem _)

theorem borelToGL_eq_one_iff (b : BorelGroup n) (hb : borelToGL n b = 1) :
    b = 1 := by
  have hsplit : borelToGL n (SemidirectProduct.inl b.left * SemidirectProduct.inr b.right) = 1 := by
    rw [SemidirectProduct.inl_left_mul_inr_right b]; exact hb
  rw [map_mul, borelToGL_inl, borelToGL_inr] at hsplit
  have hunit : twoGroupToGL n b.left = (suzukiTameHom n b.right)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hsplit])
  have hmat : suzukiUnipotentMatrix n (b.left.a ^ h n) b.left.b =
      suzukiTorusMatrix n (b.right ^ h n) := by
    have := congrArg Units.val hunit
    simpa [twoGroupToGL, suzukiUnipotent, suzukiTameHom, suzukiTorusHom, suzukiTorus]
      using this
  have h10 := congrArg (fun M : Matrix (Fin 4) (Fin 4) (SuzukiField n) => M 1 0) hmat
  have h31 := congrArg (fun M : Matrix (Fin 4) (Fin 4) (SuzukiField n) => M 3 1) hmat
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) (SuzukiField n) => M 0 0) hmat
  have h11 := congrArg (fun M : Matrix (Fin 4) (Fin 4) (SuzukiField n) => M 1 1) hmat
  simp [suzukiUnipotentMatrix, suzukiTorusMatrix, Matrix.diagonal] at h10 h31 h00 h11
  have hleft : b.left = 1 :=
    TwoGroup.ext (by rw [h10.1, TwoGroup.one_a]) (by rw [h31, TwoGroup.one_b])
  have hmu : (b.right : SuzukiField n) ^ h n = 1 := by
    have hstep : ((b.right : SuzukiField n) ^ h n) ^ (h n + 1) =
        ((b.right : SuzukiField n) ^ h n) ^ h n * ((b.right : SuzukiField n) ^ h n) :=
      pow_succ _ _
    rw [← h00, ← h11, one_mul] at hstep
    exact hstep.symm
  have hright : b.right = 1 := by
    have h1 : (b.right : SuzukiField n) ^ h n = (1 : SuzukiField n) ^ h n := by
      rw [one_pow]; exact hmu
    exact Units.ext ((iterateFrobenius (SuzukiField n) 2 n).injective h1)
  exact SemidirectProduct.ext (by rw [hleft]; rfl) (by rw [hright]; rfl)

/-- **The Borel group of the local tower embeds in `Sz(q)`.** -/
theorem borelToGL_injective (n : ℕ) : Function.Injective (borelToGL n) :=
  (injective_iff_map_eq_one (borelToGL n)).mpr borelToGL_eq_one_iff

/-- The Borel group of the local tower as a subgroup of `Sz(q)`: `borelToGL`
corestricted to `SuzukiSimpleGroup n`.  This is the map along which a
representation of `Sz(q)` restricts to the inertia representation at
infinity. -/
noncomputable def borelToSuzuki (n : ℕ) : BorelGroup n →* SuzukiSimpleGroup n :=
  (borelToGL n).codRestrict (SuzukiSimpleGroup n) borelToGL_mem

@[simp] theorem borelToSuzuki_coe (b : BorelGroup n) :
    ((borelToSuzuki n b : SuzukiSimpleGroup n) : GL (Fin 4) (SuzukiField n)) =
      borelToGL n b := rfl

theorem borelToSuzuki_injective (n : ℕ) : Function.Injective (borelToSuzuki n) := by
  intro x y hxy
  exact borelToGL_injective n (congrArg Subtype.val hxy)

/-- The image of the Borel group in `Sz(q)` has order `q^2 (q-1)`. -/
theorem borelToGL_range_card (n : ℕ) :
    Nat.card (borelToGL n).range = q n ^ 2 * (q n - 1) := by
  rw [← borelGroup_card n]
  exact Nat.card_congr (Equiv.ofInjective _ (borelToGL_injective n)).symm

end Suzuki
