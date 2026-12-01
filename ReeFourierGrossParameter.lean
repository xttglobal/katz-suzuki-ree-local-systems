/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossStalk

/-! The semilinear action fixes the descended geometric point. The
exponent is the original product-cover parameter at this point. -/

noncomputable section
namespace Ree.FourierGrossStalk
open Polynomial CategoryTheory AlgebraicGeometry

variable {F K : Type} [Field F] [CharP F 3] [Field K] [CharP K 3] [Algebra F K]

omit [CharP F 3] [CharP K 3] in
theorem descendedParameter_fixed (n : ℕ) (s η : Kˣ) (σ : K ≃+* K)
    (hσ : σ (s : K) = ((η * s : Kˣ) : K)) (hη : η ^ (q n - 1) = 1)
    (fixedF : ∀ x : F, σ (algebraMap F K x) = algebraMap F K x) :
    σ.toRingHom.comp (originalDescendedLocalParameter (F := F) n s) =
      originalDescendedLocalParameter (F := F) n s := by
  let u := s ^ (q n * (q n - 1))
  have hu : Units.map σ.toRingHom.toMonoidHom u = u := by
    have hs : Units.map σ.toRingHom.toMonoidHom s = η * s := Units.ext hσ
    rw [show u = s ^ (q n * (q n - 1)) from rfl, map_pow, hs, mul_pow,
      Nat.mul_comm (q n), pow_mul η, hη, one_pow, one_mul]
  apply RingHom.ext
  intro p
  change σ (LaurentPolynomial.eval₂ (algebraMap F K) u p) =
    LaurentPolynomial.eval₂ (algebraMap F K) u p
  induction p using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, hp, hr]
  | C_mul_T i x =>
      rw [LaurentPolynomial.eval₂_C_mul_T, map_mul, fixedF]
      congr 1
      exact congrArg Units.val (by rw [map_zpow, hu] :
        Units.map σ.toRingHom.toMonoidHom (u ^ i) = u ^ i)

omit [CharP F 3] [CharP K 3] in
theorem descendedPoint_fixed (n : ℕ) (s η : Kˣ) (σ : K ≃+* K)
    (hσ : σ (s : K) = ((η * s : Kˣ) : K)) (hη : η ^ (q n - 1) = 1)
    (fixedF : ∀ x : F, σ (algebraMap F K x) = algebraMap F K x) :
    (Scheme.Spec.mapIso σ.toCommRingCatIso.op).hom ≫ descendedPoint (F := F) n s =
      descendedPoint (F := F) n s := by
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (originalDescendedLocalParameter (F := F) n s)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, descendedParameter_fixed n s η σ hσ hη fixedF]

end Ree.FourierGrossStalk
