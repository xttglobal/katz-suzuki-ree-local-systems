/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.SecondTranslation
import Suzuki.FirstValuation
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Eval.Irreducible

/-! The rational function field of the standard Suzuki plane equation
over the geometric constants. Irreducibility follows by base change to
the first explicit Laurent extension. This avoids assuming that the
displayed plane equation defines the function field. -/
noncomputable section
namespace Suzuki.GrossPlane
open Polynomial IntermediateField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants
local notation "K₀" => RatFunc GeometricConstants
variable (n : ℕ)

abbrev firstConstantsAlgebra : Algebra k (FirstExtension k n) :=
  ((algebraMap F (FirstExtension k n)).comp (algebraMap k F)).toAlgebra
local instance : Algebra k (FirstExtension k n) := firstConstantsAlgebra n

private theorem firstConstants_bounded (a : k) :
    firstValuation k n (algebraMap k (FirstExtension k n) a) ≤ 1 := by
  apply (firstValuation_base_le_one_iff k n (algebraMap k F a)).mpr
  apply (LaurentSeries.val_le_one_iff_eq_coe k _).mpr
  exact ⟨PowerSeries.C a,by simp [LaurentSeries.algebraMap_apply,HahnSeries.C_apply]⟩

private theorem firstConstants_trivial : (firstValuation k n).IsTrivialOn k := by
  constructor
  intro a ha
  have h := firstConstants_bounded n a⁻¹
  rw [map_inv₀,map_inv₀] at h
  have nz : firstValuation k n (algebraMap k (FirstExtension k n) a) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr ha)
  exact le_antisymm (firstConstants_bounded n a) ((inv_le_one₀ (lt_of_le_of_ne zero_le nz.symm)).mp h)

theorem firstR_transcendental : Transcendental k (firstR k n) := by
  letI := firstConstants_trivial n
  have h := firstValuation_R_gt_one k n
  apply Valuation.transcendental_of_ne_one k (v := firstValuation k n) _ _ h.ne'
  intro hz
  rw [hz,map_zero] at h
  exact (not_lt_of_ge zero_le) h

/-- Embed the rational x-line in the explicit first Laurent field by
x ↦ R. This evaluation is injective since R has a pole. -/
def firstRationalMap : K₀ →ₐ[k] FirstExtension k n :=
  (adjoin k {firstR k n}).val.comp (RatFunc.algEquivOfTranscendental _ (firstR_transcendental n)).toAlgHom

theorem firstRationalMap_X : firstRationalMap n RatFunc.X = firstR k n :=
  RatFunc.algEquivOfTranscendental_X _ _

def equation : K₀[X] :=
  additiveTowerPolynomial n (RatFunc.X ^ h n * (RatFunc.X ^ q n + RatFunc.X))

theorem equation_irreducible : Irreducible (equation n) := by
  apply Polynomial.Monic.irreducible_of_irreducible_map (firstRationalMap n).toRingHom _
    (additiveTowerPolynomial_monic n _)
  rw [additiveTowerPolynomial_map]
  change Irreducible (additiveTowerPolynomial n (firstRationalMap n _))
  rw [map_mul,map_add,map_pow,map_pow,firstRationalMap_X,firstR_equation]
  exact secondPolynomial_irreducible k n (geometricFiniteEmbedding n)

instance : Fact (Irreducible (equation n)) := ⟨equation_irreducible n⟩

/-- The plane function field k(x)[z]/(z^q+z−x^h(x^q+x)). -/
abbrev FieldModel := AdjoinRoot (equation n)

instance : CharP (FieldModel n) 2 := charP_of_injective_ringHom (algebraMap K₀ (FieldModel n)).injective 2

def R : FieldModel n := algebraMap K₀ (FieldModel n) RatFunc.X
def Z : FieldModel n := AdjoinRoot.root (equation n)

theorem relation : Z n ^ q n + Z n = R n ^ h n * (R n ^ q n + R n) := by
  have hzero := AdjoinRoot.eval₂_root (equation n)
  change (equation n).eval₂ (algebraMap K₀ (FieldModel n)) (Z n) = 0 at hzero
  change Polynomial.aeval (Z n) (equation n) = 0 at hzero
  change Polynomial.aeval _ (additiveTowerPolynomial n
    (RatFunc.X ^ h n * (RatFunc.X ^ q n + RatFunc.X) : K₀)) = 0 at hzero
  rw [additiveTowerPolynomial_aeval,map_mul,map_add,map_pow,map_pow] at hzero
  change Z n ^ q n + Z n + (R n ^ h n * (R n ^ q n + R n)) = 0 at hzero
  exact (eq_neg_of_add_eq_zero_left hzero).trans (CharTwo.neg_eq _)

theorem projection_degree : Module.finrank K₀ (FieldModel n) = q n := by
  change Module.finrank K₀ (K₀[X] ⧸ Ideal.span {equation n}) = _
  rw [finrank_quotient_span_eq_natDegree]
  exact additiveTowerPolynomial_natDegree _ _

end Suzuki.GrossPlane
