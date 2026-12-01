/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlanePlaceSource
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.Finite.Valuation

/-! Evaluation and generation for the geometric Suzuki function field. -/
noncomputable section
namespace Suzuki.GrossPlane
open Polynomial IntermediateField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
local notation "k" => GeometricConstants
local notation "K₀" => RatFunc GeometricConstants
variable (n : ℕ) {E : Type*} [Field E] [Algebra k E]

/-- Any valuation on a field over the geometric constants is trivial on constants. -/
theorem trivialOnConstants {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ) :
    v.IsTrivialOn k := by
  constructor
  intro a ha
  by_contra h
  exact Valuation.transcendental_of_ne_one (ZMod 2)
    (v := v.comap (algebraMap k E)) a ha h (Algebra.IsAlgebraic.isAlgebraic a)

theorem R_transcendental : Transcendental k (R n) :=
  (transcendental_algebraMap_iff (algebraMap K₀ (FieldModel n)).injective).mpr RatFunc.transcendental_X

def rationalEval (r : E) (hr : Transcendental k r) : K₀ →ₐ[k] E :=
  (adjoin k {r}).val.comp (RatFunc.algEquivOfTranscendental r hr).toAlgHom

theorem rationalEval_X (r : E) (hr : Transcendental k r) : rationalEval r hr RatFunc.X = r :=
  RatFunc.algEquivOfTranscendental_X _ _

private theorem root_of_relation (r z : E) (hr : Transcendental k r)
    (hz : z ^ q n + z = r ^ h n * (r ^ q n + r)) :
    (equation n).eval₂ (rationalEval r hr) z = 0 := by
  rw [← Polynomial.eval_map]
  change ((additiveTowerPolynomial n _).map _).eval z = _
  rw [additiveTowerPolynomial_map,additiveTowerPolynomial_eval,map_mul,map_pow,map_add,map_pow]
  simp only [RingHom.coe_coe, rationalEval_X, hz]
  letI : CharP E 2 := charP_of_injective_ringHom (algebraMap k E).injective 2
  exact CharTwo.add_self_eq_zero _

/-- Substitute a geometric solution with transcendental first coordinate into the plane field. -/
def evaluate (r z : E) (hr : Transcendental k r)
    (hz : z ^ q n + z = r ^ h n * (r ^ q n + r)) : FieldModel n →ₐ[k] E :=
  AdjoinRoot.liftAlgHom (equation n) (rationalEval r hr) z (root_of_relation n r z hr hz)

theorem evaluate_R (r z : E) (hr : Transcendental k r) (hz) : evaluate n r z hr hz (R n) = r :=
  (AdjoinRoot.liftAlgHom_of _ _ _ _ _).trans (rationalEval_X r hr)

theorem evaluate_Z (r z : E) (hr : Transcendental k r) (hz) : evaluate n r z hr hz (Z n) = z :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem rational_ext {f g : K₀ →ₐ[k] E} (hx : f RatFunc.X = g RatFunc.X) : f = g := by
  ext1 y
  have hy : y ∈ adjoin k {(RatFunc.X : K₀)} := by rw [RatFunc.adjoin_X]; trivial
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx' => rwa [Set.mem_singleton_iff.mp hx']
  | algebraMap a => exact (f.commutes a).trans (g.commutes a).symm
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | inv x _ hx => simp only [map_inv₀,hx]
  | mul x y _ _ hx hy => simp only [map_mul,hx,hy]

theorem coordinates_ext {f g : FieldModel n →ₐ[k] E}
    (hr : f (R n) = g (R n)) (hz : f (Z n) = g (Z n)) : f = g :=
  AdjoinRoot.algHom_ext' (rational_ext hr) hz

theorem coordinates_generate : adjoin k ({R n, Z n} : Set (FieldModel n)) = ⊤ := by
  let S := adjoin k ({R n, Z n} : Set (FieldModel n))
  let r : S := ⟨R n, subset_adjoin _ _ (by simp)⟩
  let z : S := ⟨Z n, subset_adjoin _ _ (by simp)⟩
  have hr : Transcendental k r := (isAlgebraic_algHom_iff S.val S.val.injective).not.mp
    (R_transcendental n)
  have hz : z ^ q n + z = r ^ h n * (r ^ q n + r) := Subtype.ext (relation n)
  let f := evaluate n r z hr hz
  have h : S.val.comp f = AlgHom.id k (FieldModel n) :=
    coordinates_ext n (congrArg Subtype.val (evaluate_R n r z hr hz))
      (congrArg Subtype.val (evaluate_Z n r z hr hz))
  apply top_unique
  intro x _
  have heq : (f x : FieldModel n) = x := DFunLike.congr_fun h x
  exact heq ▸ (f x).property

end Suzuki.GrossPlane
