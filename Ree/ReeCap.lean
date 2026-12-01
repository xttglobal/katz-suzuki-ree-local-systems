/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixOrthogonal
public import Ree.BruhatCoordinates
public import Ree.HeckeNorm
public import Mathlib.LinearAlgebra.Projectivization.Basic

@[expose] public noncomputable section

/-! # A concrete singular cap of q³+1 points

The projective points are represented by the first coordinate vector and
the last columns of the wild matrices. Distinct representatives have
nonzero orthogonal pairing. Incidence counts are a further step.
-/

namespace Ree

open Matrix
open scoped Classical

variable (n : ℕ)

noncomputable def reeCapVector : MatrixCosetIndex n → (Fin 7 → ReeField n)
  | none => Pi.single 0 1
  | some u => klmWildMatrixHom n u *ᵥ Pi.single 6 1

theorem reeCapVector_ne_zero (i : MatrixCosetIndex n) : reeCapVector n i ≠ 0 := by
  intro hz
  cases i with
  | none => simpa [reeCapVector] using congrFun hz 0
  | some u =>
    simpa [reeCapVector, Matrix.mulVec_single_one, klmWildMatrixHom, klmMatrix] using congrFun hz 6

theorem reeCapVector_pair_none_some (u : ThreeGroup n (ReeField n)) :
    reeBilinear (ReeField n) (reeCapVector n none) (reeCapVector n (some u)) = 1 := by
  simp [reeCapVector, reeBilinear_apply, klmWildMatrixHom, klmMatrix]

theorem reeCapVector_pair_some (u v : ThreeGroup n (ReeField n)) :
    reeBilinear (ReeField n) (reeCapVector n (some u)) (reeCapVector n (some v)) =
      klmWildMatrixHom n (u⁻¹*v) 0 6 := by
  have hh := reeBilinear_preserved_of_gram (klmWild_preserves_gram n u)
    (Pi.single 6 1) (klmWildMatrixHom n (u⁻¹*v) *ᵥ Pi.single 6 1)
  rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel_left] at hh
  simpa [reeCapVector, reeBilinear_apply, Matrix.mulVec_single_one] using hh

theorem reeCapVector_pair_eq_zero_iff (i j : MatrixCosetIndex n) :
    reeBilinear (ReeField n) (reeCapVector n i) (reeCapVector n j) = 0 ↔ i = j := by
  cases i with
  | none =>
    cases j with
    | none => simp [reeCapVector, reeBilinear_apply]
    | some v => simp [reeCapVector_pair_none_some]
  | some u =>
    cases j with
    | none => rw [reeBilinear_symm]; simp [reeCapVector_pair_none_some]
    | some v =>
      rw [reeCapVector_pair_some, klmWild_corner_eq_zero_iff, inv_mul_eq_one]
      simp

theorem reeCapVector_singular (i : MatrixCosetIndex n) : reeQuadric (reeCapVector n i) = 0 := by
  have hh := (reeCapVector_pair_eq_zero_iff n i i).mpr rfl
  simpa only [reeBilinear_self, neg_eq_zero] using hh

noncomputable def reeCapPoint (i : MatrixCosetIndex n) :
    Projectivization (ReeField n) (Fin 7 → ReeField n) :=
  Projectivization.mk (ReeField n) (reeCapVector n i) (reeCapVector_ne_zero n i)

theorem reeCapPoint_injective : Function.Injective (reeCapPoint n) := by
  intro i j hij
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' (ReeField n) _ _ _ _).mp hij
  apply (reeCapVector_pair_eq_zero_iff n i j).mp
  have hh := congrArg (fun x => reeBilinear (ReeField n) x (reeCapVector n j)) ha
  have hz := (reeCapVector_pair_eq_zero_iff n j j).mpr rfl
  simpa only [map_smul, LinearMap.smul_apply, hz, smul_zero] using hh.symm

noncomputable def reeCap : Set (Projectivization (ReeField n) (Fin 7 → ReeField n)) :=
  Set.range (reeCapPoint n)

theorem reeCap_card : Nat.card (reeCap n) = q n^3+1 := by
  rw [reeCap, ← Nat.card_congr (Equiv.ofInjective (reeCapPoint n) (reeCapPoint_injective n))]
  exact matrixCosetIndex_card n

theorem reeQuadric_smul {k : Type*} [CommRing k] (a : k) (x : Fin 7 → k) :
    reeQuadric (a • x) = a^2*reeQuadric x := by
  simp only [reeQuadric, Pi.smul_apply, smul_eq_mul]
  ring

theorem reeCapPoint_rep_singular (i : MatrixCosetIndex n) :
    reeQuadric (reeCapPoint n i).rep = 0 := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep
    (ReeField n) (reeCapVector n i) (reeCapVector_ne_zero n i)
  change reeQuadric (Projectivization.mk (ReeField n) _ _).rep = 0
  rw [← ha]
  change reeQuadric ((a : ReeField n) • reeCapVector n i) = 0
  rw [reeQuadric_smul, reeCapVector_singular, mul_zero]

theorem reeCapPoint_rep_pair_ne_zero (i j : MatrixCosetIndex n) (hij : i ≠ j) :
    reeBilinear (ReeField n) (reeCapPoint n i).rep (reeCapPoint n j).rep ≠ 0 := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep
    (ReeField n) (reeCapVector n i) (reeCapVector_ne_zero n i)
  obtain ⟨b,hb⟩ := Projectivization.exists_smul_eq_mk_rep
    (ReeField n) (reeCapVector n j) (reeCapVector_ne_zero n j)
  change reeBilinear (ReeField n) (Projectivization.mk (ReeField n) _ _).rep
    (Projectivization.mk (ReeField n) _ _).rep ≠ 0
  rw [← ha, ← hb]
  change reeBilinear (ReeField n) ((a : ReeField n) • reeCapVector n i)
    ((b : ReeField n) • reeCapVector n j) ≠ 0
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_ne_zero b.ne_zero (mul_ne_zero a.ne_zero
    (fun h => hij ((reeCapVector_pair_eq_zero_iff n i j).mp h)))

theorem reeCap_singular (p : reeCap n) : reeQuadric p.1.rep = 0 := by
  obtain ⟨i,hi⟩ := p.property
  rw [← hi]
  exact reeCapPoint_rep_singular n i

theorem reeCap_pair_ne_zero (p r : reeCap n) (hpr : p ≠ r) :
    reeBilinear (ReeField n) p.1.rep r.1.rep ≠ 0 := by
  obtain ⟨i,hi⟩ := p.property
  obtain ⟨j,hj⟩ := r.property
  rw [← hi, ← hj]
  apply reeCapPoint_rep_pair_ne_zero n i j
  intro he
  exact hpr (Subtype.ext (hi.symm.trans ((congrArg (reeCapPoint n) he).trans hj)))

theorem quadraticHeckeCoefficient_eq_cap_triple [Fintype (ReeField n)]
    (u : ThreeGroup n (ReeField n)) (hu : u ≠ 1) :
    quadraticHeckeCoefficient n u = -quadraticChar (ReeField n)
      (reeBilinear (ReeField n) (reeCapVector n none) (reeCapVector n (some 1)) *
       reeBilinear (ReeField n) (reeCapVector n (some 1)) (reeCapVector n (some u)) *
       reeBilinear (ReeField n) (reeCapVector n (some u)) (reeCapVector n none)) := by
  rw [quadraticHeckeCoefficient_eq_corner n u hu, reeCapVector_pair_none_some,
    reeCapVector_pair_some, reeBilinear_symm (reeCapVector n (some u)),
    reeCapVector_pair_none_some]
  simp

end Ree
