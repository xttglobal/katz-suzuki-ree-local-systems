/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTorusCoordinatesSource
import SuzukiGrossPlaneMarkedFiberSource

/-! The affine torus cover of the Suzuki plane, presented by the three
monic equations for U, R and Z over the Laurent coordinate ring.
The torus coordinate is the reciprocal of t. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory AlgebraicGeometry Polynomial Ladic GrossMonodromy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

structure EtaleMonicEquation (A : Type) [CommRing A] where
  poly : A[X]
  monic : poly.Monic
  positive : 0 < poly.natDegree
  etale : Algebra.Etale A (AdjoinRoot poly)

namespace EtaleMonicEquation
variable {A : Type} [CommRing A] (E : EtaleMonicEquation A)
abbrev Ring := AdjoinRoot E.poly
def root : E.Ring := AdjoinRoot.root E.poly
instance : Nontrivial E.Ring := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  have hn : ¬ IsUnit E.poly := by
    intro hu
    have h := E.positive
    rw [E.monic.eq_one_of_isUnit hu,natDegree_one] at h
    omega
  simpa using hn
instance : Module.Free A E.Ring := E.monic.free_adjoinRoot
instance : Module.Finite A E.Ring := E.monic.finite_adjoinRoot
instance : Algebra.Etale A E.Ring := E.etale
instance [CharP A 2] : CharP E.Ring 2 := charP_of_injective_algebraMap' A 2

def toBase : Spec (.of E.Ring) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A E.Ring))
instance : IsFinite E.toBase := by
  rw [toBase,IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance
instance : AlgebraicGeometry.Etale E.toBase := by
  rw [toBase,HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)]
  exact RingHom.etale_algebraMap.mpr E.etale

theorem degree [Nontrivial A] : Module.finrank A E.Ring = E.poly.natDegree :=
  (AdjoinRoot.powerBasis' E.monic).finrank

end EtaleMonicEquation

variable (n : ℕ) {A : Type} [CommRing A] [Nontrivial A] [CharP A 2] (t : Aˣ)

def uStage : EtaleMonicEquation A where
  poly := torusEquation n t
  monic := (torusEquation_monic_degree n t).1
  positive := (torusEquation_monic_degree n t).2 ▸ Nat.succ_pos _
  etale := torusEquation_etale n t

def rStage : EtaleMonicEquation (uStage n t).Ring where
  poly := torusREquation n (uStage n t).root
  monic := (torusR_monic_degree n _).1
  positive := by rw [(torusR_monic_degree n _).2]; have h := q_gt_one n; exact Nat.mul_pos (by omega) (by omega)
  etale := torusR_etale (A := (uStage n t).Ring) n (torusEquation_units n t).1.unit

def zCoefficient : (rStage n t).Ring :=
  let r := (rStage n t).root
  r ^ h n * (r ^ q n + r)

def zStage : EtaleMonicEquation (rStage n t).Ring where
  poly := torusZEquation n (zCoefficient n t)
  monic := (torusZ_monic_degree n _).1
  positive := (torusZ_monic_degree n (zCoefficient n t)).2 ▸ (Nat.zero_lt_one.trans (q_gt_one n))
  etale := torusZ_etale n _

def planeTorusMap : Spec (.of (zStage n t).Ring) ⟶ Spec (.of A) :=
  (zStage n t).toBase ≫ (rStage n t).toBase ≫ (uStage n t).toBase

instance : IsFinite (planeTorusMap n t) := by unfold planeTorusMap; infer_instance
instance : AlgebraicGeometry.Etale (planeTorusMap n t) := by unfold planeTorusMap; infer_instance

theorem planeTorusMap_spec : planeTorusMap n t =
    Spec.map (CommRingCat.ofHom (algebraMap A (zStage n t).Ring)) := by
  unfold planeTorusMap EtaleMonicEquation.toBase
  rw [←Spec.map_comp,←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  rw [IsScalarTower.algebraMap_eq A (rStage n t).Ring (zStage n t).Ring,
    IsScalarTower.algebraMap_eq A (uStage n t).Ring (rStage n t).Ring]
  rfl

theorem planeTorus_degree : Module.finrank A (zStage n t).Ring = (q n ^ 2 + 1) * q n ^ 2 * (q n - 1) := by
  letI : Module.Free A (rStage n t).Ring := Module.Free.trans (S := (uStage n t).Ring)
  rw [←Module.finrank_mul_finrank A (rStage n t).Ring (zStage n t).Ring,
    ←Module.finrank_mul_finrank A (uStage n t).Ring (rStage n t).Ring,
    (uStage n t).degree,(rStage n t).degree,(zStage n t).degree]
  change (torusEquation n t).natDegree * (torusREquation n _).natDegree * (torusZEquation n _).natDegree = _
  rw [(torusEquation_monic_degree n t).2,(torusR_monic_degree n _).2,(torusZ_monic_degree n _).2]
  ring

def inverseTorusUnit (k : Type) [Field k] : (LaurentPolynomial k)ˣ :=
  (LaurentPolynomial.isUnit_T (-1 : ℤ)).unit

instance (k : Type) [Field k] [CharP k 2] : CharP (LaurentPolynomial k) 2 :=
  charP_of_injective_algebraMap (algebraMap k (LaurentPolynomial k)).injective 2

def planeTorusCover : FiniteEtaleOver (multiplicativeLine GeometricConstants) :=
  MorphismProperty.Over.mk ⊤ (planeTorusMap n (inverseTorusUnit GeometricConstants))
    ⟨inferInstance,inferInstance⟩

end Suzuki.GrossPlane
