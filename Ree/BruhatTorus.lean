/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatCells
public import Ree.NormAnisotropy

@[expose] public noncomputable section

/-! # Torus parameters for the Ree Bruhat factorization -/

namespace Ree

open Matrix

noncomputable def titsUnit (n : ℕ) : (ReeField n)ˣ →* (ReeField n)ˣ :=
  Units.map (reeTitsTheta n).toMonoidHom

@[simp] theorem titsUnit_val (n : ℕ) (x : (ReeField n)ˣ) :
    (titsUnit n x : ReeField n) = reeTitsTheta n x := rfl

@[simp] theorem titsUnit_twice (n : ℕ) (x : (ReeField n)ˣ) :
    titsUnit n (titsUnit n x) = x^3 := by
  apply Units.ext
  simp

theorem thetaUnit_cube (n : ℕ) (x : (ReeField n)ˣ) :
    (thetaUnit n x)^3 = titsUnit n x := by
  apply Units.ext
  rfl

noncomputable def bruhatTorusParameter (n : ℕ) (x : (ReeField n)ˣ) : (ReeField n)ˣ :=
  -(titsUnit n x) / x^2

theorem bruhatTorusWeights (n : ℕ) (x : (ReeField n)ˣ) :
    (fun i => (klmTorusWeights n (bruhatTorusParameter n x) i : ReeField n)) =
    ![-(x : ReeField n)⁻¹, (x : ReeField n)/reeTitsTheta n x,
      -reeTitsTheta n x/(x : ReeField n)^2, 1,
      -(x : ReeField n)^2/reeTitsTheta n x, reeTitsTheta n x/(x : ReeField n), -x] := by
  have hx : (x : ReeField n) ≠ 0 := x.ne_zero
  have hX : reeTitsTheta n (x : ReeField n) ≠ 0 := (map_ne_zero (reeTitsTheta n)).mpr hx
  funext i
  simp only [klmTorusWeights, thetaUnit_cube]
  fin_cases i <;> simp [bruhatTorusParameter, titsUnit, map_div, map_pow] <;> field_simp

theorem klmTorus_mem_matrixBorelCell (n : ℕ) (z : (ReeField n)ˣ) :
    klmTorusGL n z ∈ matrixBorelCell n := by
  refine ⟨borelTame n (z^3), ?_⟩
  rw [klmBorelGL_tame]
  change klmTorusGL n (thetaUnit n (thetaUnit n (z^3))) = klmTorusGL n z
  simp only [map_pow, thetaUnit_twice_cube]

end Ree
