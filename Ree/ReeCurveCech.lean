/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeOverlapDeck
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public noncomputable section

/-! # The two-chart section quotient of the cubic curve

The overlap coordinate is u=X⁻¹, and the infinity generator is v=u^rY.
Thus K[X,Y] contributes u^jY^i with j≤0 and K[u,v] contributes u^jY^i
with j≥ir, for 0≤i<3. Their quotient has basis u^jY^i=X⁻ʲY^i for i=1,2
and 0<j<ir. Reflection acts by (-1)^j.

This is the classical monic Artin–Schreier two-affine-chart calculation,
for the phase of Katz 2019, §3.

The quotient is defined using the two overlap maps, not by its expected
dimension. Its comparison with derived coherent H¹ requires affine acyclicity
and the Čech comparison theorem, which are not used in this module.
-/

namespace Ree.InfinityChart
open Polynomial Ladic
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]

def monicCubicBasis {A : Type*} [CommRing A] [Nontrivial A]
    (p : A[X]) (hp : p.Monic) (hd : p.natDegree = 3) :
    Module.Basis (Fin 3) A (AdjoinRoot p) :=
  (AdjoinRoot.powerBasis' hp).basis.reindex (finCongr hd)

theorem monicCubicBasis_apply {A : Type*} [CommRing A] [Nontrivial A]
    (p : A[X]) (hp : p.Monic) (hd : p.natDegree = 3) (i : Fin 3) :
    monicCubicBasis p hp hd i = AdjoinRoot.root p ^ (i : ℕ) := by
  rw [monicCubicBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- The Laurent/power basis of the overlap algebra. -/
def overlapSectionBasis (n : ℕ) (s : K) :
    Module.Basis (ℤ × Fin 3) K (OverlapAlgebra n s) :=
  (AddMonoidAlgebra.basis ℤ K).smulTower
    (monicCubicBasis (primeASPolynomial 3 (oppositePhase n s))
      (primeASPolynomial_monic 3 _) (primeASPolynomial_natDegree 3 _))

theorem overlapSectionBasis_apply (n : ℕ) (s : K) (a : ℤ × Fin 3) :
    overlapSectionBasis n s a =
      algebraMap K[T;T⁻¹] _ (LaurentPolynomial.T a.1) *
        primeASGenerator 3 (oppositePhase n s) ^ (a.2 : ℕ) := by
  rw [overlapSectionBasis, Module.Basis.smulTower_apply, monicCubicBasis_apply,
    Algebra.smul_def]
  rfl

def affineSectionBasis (n : ℕ) (s : K) :
    Module.Basis (ℕ × Fin 3) K (QuadraticLocalCurveAlgebra n s) :=
  (Polynomial.basisMonomials K).smulTower
    (monicCubicBasis (primeASPolynomial 3 (quadraticLocalCubicPhase n s))
      (primeASPolynomial_monic 3 _) (primeASPolynomial_natDegree 3 _))

theorem affineSectionBasis_apply (n : ℕ) (s : K) (a : ℕ × Fin 3) :
    affineSectionBasis n s a =
      quadraticLocalCurveX n s ^ a.1 * quadraticLocalCurveY n s ^ (a.2 : ℕ) := by
  rw [affineSectionBasis, Module.Basis.smulTower_apply, monicCubicBasis_apply,
    Polynomial.coe_basisMonomials]
  dsimp only
  rw [monomial_one_right_eq_X_pow, Algebra.smul_def, map_pow]
  rfl

def infinitySectionBasis (n : ℕ) (s : K) :
    Module.Basis (ℕ × Fin 3) K (CoordinateAlgebra n s) :=
  (Polynomial.basisMonomials K).smulTower
    (monicCubicBasis (equation n s) (equation_monic n s) (equation_natDegree n s))

theorem infinitySectionBasis_apply (n : ℕ) (s : K) (a : ℕ × Fin 3) :
    infinitySectionBasis n s a = infinityU n s ^ a.1 * infinityV n s ^ (a.2 : ℕ) := by
  rw [infinitySectionBasis, Module.Basis.smulTower_apply, monicCubicBasis_apply,
    Polynomial.coe_basisMonomials]
  dsimp only
  rw [monomial_one_right_eq_X_pow, Algebra.smul_def, map_pow]
  rfl

theorem affineSectionBasis_image (n : ℕ) (s : K) (a : ℕ × Fin 3) :
    affineToOverlapAlg n s (affineSectionBasis n s a) =
      overlapSectionBasis n s (-(a.1 : ℤ), a.2) := by
  rw [affineSectionBasis_apply, map_mul, map_pow, map_pow,
    affineToOverlapAlg_X, affineToOverlapAlg_Y, overlapSectionBasis_apply,
    ← map_pow, LaurentPolynomial.T_pow]
  congr 2
  ring

theorem infinitySectionBasis_image (n : ℕ) (s : K) (hs : s ≠ 0)
    (a : ℕ × Fin 3) :
    infinityToOverlapAlg n s hs (infinitySectionBasis n s a) =
      overlapSectionBasis n s ((a.1 : ℤ) + (a.2 : ℕ)*scaleExponent n, a.2) := by
  rw [infinitySectionBasis_apply, map_mul, map_pow, map_pow,
    overlap_coordinate_scaling, infinityToOverlapAlg_U, affineToOverlapAlg_Y,
    mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, overlapSectionBasis_apply,
    ← map_pow, LaurentPolynomial.T_pow]
  congr 2
  push_cast
  ring

theorem range_eq_span_basis_image {A B I : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (b : Module.Basis I K A) (f : A →ₗ[K] B) :
    LinearMap.range f = Submodule.span K (Set.range (fun i => f (b i))) := by
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  rfl

/-- The coboundaries of the two-affine-chart section complex. The sum of
the images is also the image of the usual difference map. -/
def cechBoundaries (n : ℕ) (s : K) (hs : s ≠ 0) : Submodule K (OverlapAlgebra n s) :=
  LinearMap.range (affineToOverlapAlg n s).toLinearMap ⊔
    LinearMap.range (infinityToOverlapAlg n s hs).toLinearMap

/-- A quotient of regular sections on the common open chart. -/
abbrev CechQuotient (n : ℕ) (s : K) (hs : s ≠ 0) :=
  OverlapAlgebra n s ⧸ cechBoundaries n s hs

theorem affine_image_span (n : ℕ) (s : K) :
    LinearMap.range (affineToOverlapAlg n s).toLinearMap =
      Submodule.span K (overlapSectionBasis n s '' {a : ℤ × Fin 3 | a.1 ≤ 0}) := by
  rw [range_eq_span_basis_image (affineSectionBasis n s)]
  congr 1
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(-(a.1 : ℤ), a.2), by simp, (affineSectionBasis_image n s a).symm⟩
  · rintro ⟨⟨j, i⟩, hj, rfl⟩
    change j ≤ 0 at hj
    refine ⟨((-j).toNat, i), ?_⟩
    change affineToOverlapAlg n s (affineSectionBasis n s ((-j).toNat, i)) = _
    rw [affineSectionBasis_image]
    congr 1
    have hnat : (((-j).toNat : ℕ) : ℤ) = -j := Int.toNat_of_nonneg (by omega)
    simp [hnat]

theorem infinity_image_span (n : ℕ) (s : K) (hs : s ≠ 0) :
    LinearMap.range (infinityToOverlapAlg n s hs).toLinearMap =
      Submodule.span K (overlapSectionBasis n s ''
        {a : ℤ × Fin 3 | (a.2 : ℕ)*scaleExponent n ≤ a.1}) := by
  rw [range_eq_span_basis_image (infinitySectionBasis n s)]
  congr 1
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨((a.1 : ℤ)+(a.2 : ℕ)*scaleExponent n, a.2), ?_,
      (infinitySectionBasis_image n s hs a).symm⟩
    dsimp
    omega
  · rintro ⟨⟨j, i⟩, hj, rfl⟩
    change (i : ℕ)*scaleExponent n ≤ j at hj
    refine ⟨((j-(i : ℕ)*scaleExponent n).toNat, i), ?_⟩
    change infinityToOverlapAlg n s hs
      (infinitySectionBasis n s ((j-(i : ℕ)*scaleExponent n).toNat, i)) = _
    rw [infinitySectionBasis_image]
    congr 1
    have hnat : (((j-(i : ℕ)*scaleExponent n).toNat : ℕ) : ℤ) =
        j-(i : ℕ)*scaleExponent n := Int.toNat_of_nonneg (by omega)
    simp [hnat]

/-- The surviving monomials: `a.1` is the positive exponent of u=X⁻¹. -/
def cechGap (n : ℕ) : Set (ℤ × Fin 3) :=
  {a | 0 < a.1 ∧ a.1 < (a.2 : ℕ)*scaleExponent n}

theorem cechBoundaries_eq_span (n : ℕ) (s : K) (hs : s ≠ 0) :
    cechBoundaries n s hs =
      Submodule.span K (overlapSectionBasis n s '' (cechGap n)ᶜ) := by
  rw [cechBoundaries, affine_image_span, infinity_image_span,
    ← Submodule.span_union, ← Set.image_union]
  congr 2
  ext a
  simp only [cechGap, Set.mem_union, Set.mem_setOf_eq, Set.mem_compl_iff, not_and_or,
    not_lt]

def cechGapSpan (n : ℕ) (s : K) : Submodule K (OverlapAlgebra n s) :=
  Submodule.span K (Set.range (fun a : cechGap n => overlapSectionBasis n s a.val))

theorem cechGapSpan_isCompl (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsCompl (cechBoundaries n s hs) (cechGapSpan n s) := by
  rw [cechBoundaries_eq_span, cechGapSpan, ← Set.image_eq_range]
  exact (overlapSectionBasis n s).linearIndependent.isCompl_span_image
    (overlapSectionBasis n s).span_eq
    (isCompl_compl : IsCompl (cechGap n) (cechGap n)ᶜ).symm

/-- A basis of the section quotient, with representatives X⁻ʲYⁱ. -/
def cechBasis (n : ℕ) (s : K) (hs : s ≠ 0) :
    Module.Basis (cechGap n) K (CechQuotient n s hs) :=
  (Module.Basis.span ((overlapSectionBasis n s).linearIndependent.comp
    (fun a : cechGap n => a.val) Subtype.val_injective)).map
      (Submodule.quotientEquivOfIsCompl (cechBoundaries n s hs) (cechGapSpan n s)
        (cechGapSpan_isCompl n s hs)).symm

theorem cechBasis_apply (n : ℕ) (s : K) (hs : s ≠ 0) (a : cechGap n) :
    cechBasis n s hs a =
      (cechBoundaries n s hs).mkQ (overlapSectionBasis n s a.val) := by
  rw [cechBasis, Module.Basis.map_apply, Module.Basis.span_apply]
  rfl

end Ree.InfinityChart
