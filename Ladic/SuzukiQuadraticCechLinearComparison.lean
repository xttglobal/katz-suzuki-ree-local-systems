/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SuzukiQuadraticCechScalars
import Mathlib.LinearAlgebra.Quotient.Defs

/-! Canonical original-constant linearity of the Čech comparison defined earlier.
The quotient scalars come from the two chart images, not from transporting H1. -/
noncomputable section
namespace Suzuki
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
variable {K : Type} [Field K] (n : ℕ)

def quadraticCoherentAffineToOverlapAlgHom :
    ASAlgebra (quadraticASPolynomial (K := K) n) →ₐ[K] QuadraticAffineOverlap K n :=
  IsScalarTower.toAlgHom K _ _

def quadraticCoherentInfinityToOverlapAlgHom :
    QuadraticInfinityAlgebra K n →ₐ[K] QuadraticAffineOverlap K n :=
  (quadraticOverlapEquiv (K := K) n).symm.toAlgHom.comp (IsScalarTower.toAlgHom K _ _)

local instance : AddCommGroup (QuadraticAffineOverlap K n) :=
  inferInstanceAs (AddCommGroup (QuadraticAffineOverlap K n))

def quadraticCechRangeSum : Submodule (K) (QuadraticAffineOverlap K n) :=
  LinearMap.range (quadraticCoherentAffineToOverlapAlgHom (K := K) n).toLinearMap ⊔
    LinearMap.range (quadraticCoherentInfinityToOverlapAlgHom (K := K) n).toLinearMap

theorem quadraticCechRangeSum_toAddSubgroup :
    (quadraticCechRangeSum (K := K) n).toAddSubgroup = quadraticCechBoundaries (K := K) n := by
  unfold quadraticCechRangeSum quadraticCechBoundaries
  rw [Submodule.sup_toAddSubgroup]
  have ha : (LinearMap.range (quadraticCoherentAffineToOverlapAlgHom (K := K) n).toLinearMap).toAddSubgroup =
      AddMonoidHom.range (quadraticCoherentAffineToOverlap (K := K) n).toAddMonoidHom :=
    LinearMap.range_toAddSubgroup _
  have hb : (LinearMap.range (quadraticCoherentInfinityToOverlapAlgHom (K := K) n).toLinearMap).toAddSubgroup =
      AddMonoidHom.range (quadraticCoherentInfinityToOverlap (K := K) n).toAddMonoidHom :=
    LinearMap.range_toAddSubgroup _
  exact congrArg₂ (fun p q : AddSubgroup (QuadraticAffineOverlap K n) => p ⊔ q) ha hb

/-- Use exactly the carrier of the previously checked additive quotient. -/
def quadraticCechSubmodule : Submodule (K) (QuadraticAffineOverlap K n) where
  carrier := quadraticCechBoundaries (K := K) n
  zero_mem' := (quadraticCechBoundaries (K := K) n).zero_mem
  add_mem' := (quadraticCechBoundaries (K := K) n).add_mem
  smul_mem' a x hx := by
    have h := quadraticCechRangeSum_toAddSubgroup (K := K) n
    have hx' : x ∈ quadraticCechRangeSum (K := K) n := by
      change x ∈ (quadraticCechRangeSum (K := K) n).toAddSubgroup
      rw [h]
      exact hx
    change a • x ∈ quadraticCechBoundaries (K := K) n
    rw [← h]
    exact (quadraticCechRangeSum (K := K) n).smul_mem a hx'

theorem quadraticCechSubmodule_toAddSubgroup :
    (quadraticCechSubmodule (K := K) n).toAddSubgroup = quadraticCechBoundaries (K := K) n := rfl

theorem quadraticCechSubmodule_eq_rangeSum :
    quadraticCechSubmodule (K := K) n = quadraticCechRangeSum (K := K) n := by
  ext x
  change x ∈ quadraticCechBoundaries (K := K) n ↔ x ∈ (quadraticCechRangeSum (K := K) n).toAddSubgroup
  rw [quadraticCechRangeSum_toAddSubgroup]

instance (priority := 2000) quadraticCechQuotientSMul :
    SMul (K) (QuadraticCechQuotient (K := K) n) :=
  inferInstanceAs (SMul (K)
    (QuadraticAffineOverlap K n ⧸ quadraticCechSubmodule (K := K) n))

instance (priority := 2000) quadraticCechQuotientModule :
    Module (K) (QuadraticCechQuotient (K := K) n) :=
  inferInstanceAs (Module (K)
    (QuadraticAffineOverlap K n ⧸ quadraticCechSubmodule (K := K) n))

set_option backward.isDefEq.respectTransparency false in
theorem quadraticCechHOneAddEquiv_smul (a : K)
    (x : QuadraticCechQuotient (K := K) n) :
    quadraticCechHOneAddEquiv (K := K) n (a • x) = a • quadraticCechHOneAddEquiv (K := K) n x := by
  obtain ⟨y, rfl⟩ := (quadraticCechSubmodule (K := K) n).mkQ_surjective x
  change quadraticCechHOneAddEquiv (K := K) n (QuotientAddGroup.mk (a • y)) =
    a • quadraticCechHOneAddEquiv (K := K) n (QuotientAddGroup.mk y)
  rw [quadraticCechHOneAddEquiv_mk, quadraticCechHOneAddEquiv_mk]
  exact (quadraticCoherentOverlapBoundaryLinearMap (K := K) n).map_smul a y

def quadraticCechHOneLinearEquiv :
    QuadraticCechQuotient (K := K) n ≃ₗ[K] QuadraticCoherentHOne (K := K) n :=
  { quadraticCechHOneAddEquiv (K := K) n with map_smul' := quadraticCechHOneAddEquiv_smul (K := K) n }

theorem quadraticCechHOneLinearEquiv_toAddEquiv :
    (quadraticCechHOneLinearEquiv (K := K) n).toAddEquiv = quadraticCechHOneAddEquiv (K := K) n := rfl

end Suzuki
