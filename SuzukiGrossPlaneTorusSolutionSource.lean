/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTorusCoverSource

/-! Evaluation of the affine torus chart at solutions of its three equations. -/
noncomputable section
namespace Suzuki.GrossPlane
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {A E : Type} [CommRing A] [Nontrivial A] [CharP A 2] [CommRing E] [Algebra A E]
    (n : ℕ) (t : Aˣ)

structure TorusSolution where
  u : E
  r : E
  z : E
  u_eq : dicksonNumerator n u ^ e n = algebraMap A E (t : A) * u ^ (q n ^ 2)
  r_eq : (r ^ q n + r) ^ (q n - 1) = u
  z_eq : z ^ q n + z = r ^ h n * (r ^ q n + r)

namespace TorusSolution
variable {n t} (s : TorusSolution (E := E) n t)

def evalU : (uStage n t).Ring →ₐ[A] E :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId A E) s.u (by
    change (torusEquation n t).eval₂ (algebraMap A E) s.u = 0
    simp only [torusEquation,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_C,eval₂_X,
      dicksonNumerator,eval₂_add,eval₂_one]
    exact sub_eq_zero.mpr s.u_eq)

theorem evalU_root : s.evalU (uStage n t).root = s.u := AdjoinRoot.liftAlgHom_root ..

def evalR : (rStage n t).Ring →ₐ[A] E :=
  AdjoinRoot.liftAlgHom _ s.evalU s.r (by
    change (torusREquation n (uStage n t).root).eval₂ s.evalU s.r = 0
    simp only [torusREquation,additivePolynomial,eval₂_sub,eval₂_pow,eval₂_add,eval₂_X,
      eval₂_C,RingHom.coe_coe,evalU_root,s.r_eq,sub_self])

theorem evalR_root : s.evalR (rStage n t).root = s.r := AdjoinRoot.liftAlgHom_root ..

def evalZ : (zStage n t).Ring →ₐ[A] E :=
  AdjoinRoot.liftAlgHom _ s.evalR s.z (by
    change (torusZEquation n (zCoefficient n t)).eval₂ s.evalR s.z = 0
    simp only [torusZEquation,additivePolynomial,eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,
      eval₂_C,RingHom.coe_coe]
    simp only [zCoefficient,map_mul,map_pow,map_add,evalR_root,s.z_eq,sub_self])

theorem evalZ_R : s.evalZ (algebraMap (rStage n t).Ring (zStage n t).Ring (rStage n t).root) = s.r :=
  (AdjoinRoot.liftAlgHom_of ..).trans s.evalR_root

theorem evalZ_Z : s.evalZ (zStage n t).root = s.z := AdjoinRoot.liftAlgHom_root ..

def dicksonElement (n : ℕ) (t : Aˣ) : (zStage n t).Ring :=
  let r := algebraMap (rStage n t).Ring (zStage n t).Ring (rStage n t).root
  dicksonNumerator n ((r ^ q n + r) ^ (q n - 1))

theorem evalZ_dickson : s.evalZ (dicksonElement n t) = dicksonNumerator n s.u := by
  simp only [dicksonElement,dicksonNumerator,map_one,map_add,map_pow,evalZ_R,s.r_eq]

end TorusSolution
end Suzuki.GrossPlane
