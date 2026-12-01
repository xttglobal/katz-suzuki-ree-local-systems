/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.HeckeEvaluated
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public noncomputable section

/-! # The degree-D spectral projector of the Ree Hecke operator -/

namespace Ree

open Module

variable (n : ℕ) {E : Type} [Field E] [CharZero E] [Fintype (ReeField n)]

omit [Fintype (ReeField n)] in
theorem hecke_projector_denominator_ne_zero : (q n : E)+(q n : E)^2 ≠ 0 := by
  have hp : 0 < q n+q n^2 := by have := q_pos n; omega
  exact_mod_cast hp.ne'

noncomputable def quadraticHeckeProjector :
    QuadraticCoindV (E := E) n →ₗ[E] QuadraticCoindV (E := E) n :=
  ((q n : E)+(q n : E)^2)⁻¹ • ((q n : E) • LinearMap.id-quadraticHeckeLinear n)

theorem quadraticHeckeProjector_idempotent :
    IsIdempotentElem (quadraticHeckeProjector (E := E) n) := by
  change (quadraticHeckeProjector n).comp (quadraticHeckeProjector n) = quadraticHeckeProjector n
  have hh := quadraticHecke_square_evaluated (E := E) n
  apply LinearMap.ext
  intro x
  have ht := congrArg (fun f : QuadraticCoindV (E := E) n →ₗ[E] QuadraticCoindV (E := E) n => f x) hh
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply] at ht
  simp only [quadraticHeckeProjector,LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,LinearMap.id_apply,map_smul,map_sub,ht,smul_sub,smul_add,smul_smul,sub_smul]
  match_scalars
  all_goals
    have hq : (q n : E) ≠ 0 := by exact_mod_cast (q_pos n).ne'
    have hq1 : (1 : E)+q n ≠ 0 := by exact_mod_cast (show 1+q n ≠ 0 by omega)
    field_simp [hq,hq1]
    ring

omit [CharZero E] in
theorem quadraticHeckeProjector_eigen (x : QuadraticCoindV (E := E) n) :
    quadraticHeckeLinear n (quadraticHeckeProjector n x) =
      (-(q n : E)^2) • quadraticHeckeProjector n x := by
  have hh := quadraticHecke_square_evaluated (E := E) n
  have ht := congrArg (fun f : QuadraticCoindV (E := E) n →ₗ[E] QuadraticCoindV (E := E) n => f x) hh
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply] at ht
  simp only [quadraticHeckeProjector,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,
    map_smul,map_sub,ht,smul_sub,smul_add,smul_smul,sub_smul]
  module

theorem quadraticHeckeProjector_trace :
    LinearMap.trace E (QuadraticCoindV (E := E) n) (quadraticHeckeProjector n) =
      ((q n : E)^2-(q n : E)+1) := by
  rw [quadraticHeckeProjector,map_smul]
  rw [map_sub (LinearMap.trace E (QuadraticCoindV (E := E) n))]
  rw [map_smul,quadraticHecke_trace,sub_zero,LinearMap.trace_id,quadraticCoind_finrank]
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,smul_eq_mul]
  have hq : (q n : E) ≠ 0 := by exact_mod_cast (q_pos n).ne'
  have hq1 : (1 : E)+q n ≠ 0 := by exact_mod_cast (show 1+q n ≠ 0 by omega)
  field_simp [hq,hq1]
  ring

theorem quadraticHeckeProjector_range_finrank :
    finrank E (LinearMap.range (quadraticHeckeProjector (E := E) n)) = D n := by
  letI : Module.Free E (LinearMap.range (quadraticHeckeProjector (E := E) n)) :=
    Module.Free.of_divisionRing E (LinearMap.range (quadraticHeckeProjector (E := E) n))
  letI : Module.Free E (LinearMap.ker (quadraticHeckeProjector (E := E) n)) :=
    Module.Free.of_divisionRing E (LinearMap.ker (quadraticHeckeProjector (E := E) n))
  have hh := (LinearMap.IsIdempotentElem.isProj_range
    (quadraticHeckeProjector (E := E) n) (quadraticHeckeProjector_idempotent (E := E) n)).trace
  rw [quadraticHeckeProjector_trace] at hh
  apply Nat.cast_injective (R := E)
  rw [← hh,D,Nat.cast_sub (show q n ≤ q n^2+1 by have := q_pos n; nlinarith)]
  push_cast
  ring

end Ree
