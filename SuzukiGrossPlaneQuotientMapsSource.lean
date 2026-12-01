/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossConcretePlaneBranchSource

/-! Maps out of the global plane quotient are determined by the value
of its generator. The embedding of the plane field in the explicit
tower respects the geometric constants. -/
noncomputable section
namespace Suzuki.GrossPlane
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants
variable (n : ℕ)
local notation "K" => FieldModel n
local notation "Q" => quotientField n
local notation "M" => SecondExtension k n
local instance : Algebra k (FirstExtension k n) := firstConstantsAlgebra n

def planeTowerHom : K →ₐ[k] M where
  __ := toTower n
  commutes' a := by
    change toTower n (AdjoinRoot.of (equation n) (algebraMap k (RatFunc k) a)) = _
    rw [toTower,AdjoinRoot.lift_of]
    change algebraMap (FirstExtension k n) M (firstRationalMap n (algebraMap k (RatFunc k) a)) = _
    rw [(firstRationalMap n).commutes]
    exact (IsScalarTower.algebraMap_apply k (FirstExtension k n) M a).symm

theorem quotientHom_ext {E : Type*} [Field E] [Algebra k E] (f g : Q →ₐ[k] E)
    (h : f (baseCoordinate n) = g (baseCoordinate n)) : f = g := by
  let b := (quotientMap n).equivFieldRange
  have hh : f.comp b.toAlgHom = g.comp b.toAlgHom := rational_ext h
  apply AlgHom.ext
  intro a
  obtain ⟨x,rfl⟩ := b.surjective a
  exact DFunLike.congr_fun hh x

end Suzuki.GrossPlane
