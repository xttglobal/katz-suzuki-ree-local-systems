/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.HeckeSquare
public import Mathlib.LinearAlgebra.Trace

@[expose] public noncomputable section

/-! # Zero diagonal and trace of the concrete quadratic Weyl-sum operator -/

namespace Ree

open Representation ThreeGroup
open scoped BigOperators Classical

variable (n : ℕ) {E : Type} [Field E] [Fintype (ReeField n)]

noncomputable local instance heckeTraceWildFintype : Fintype (ThreeGroup n (ReeField n)) :=
  Fintype.ofEquiv (ReeField n × ReeField n × ReeField n) ThreeGroup.equivProd.symm

noncomputable local instance heckeTraceIndexFintype : Fintype (MatrixCosetIndex n) := Fintype.ofFinite _

omit [Fintype (ReeField n)] in
theorem matrixGroupWeyl_wild_ne_borel (u : ThreeGroup n (ReeField n)) (b : BorelGroup n) :
    matrixGroupWeyl n * matrixGroupWild n u ≠ matrixGroupBorel n b := by
  intro h
  apply matrixBruhatParam_none_ne_some n b (borelWild n u) 1
  simp only [matrixBruhatParam,matrixCosetRep,map_one,one_mul]
  exact h.symm

omit [Fintype (ReeField n)] in
theorem quadraticHecke_off_diagonal (u : ThreeGroup n (ReeField n)) (i : MatrixCosetIndex n) :
    ((matrixLeftBruhatEquiv n).symm
      (matrixGroupWeyl n * matrixGroupWild n u * matrixLeftBruhatEquiv n (1,i))).2 ≠ i := by
  intro h
  have hh := (matrixLeftBruhatEquiv n).apply_symm_apply
    (matrixGroupWeyl n * matrixGroupWild n u * matrixLeftBruhatEquiv n (1,i))
  generalize hk : (matrixLeftBruhatEquiv n).symm
    (matrixGroupWeyl n * matrixGroupWild n u * matrixLeftBruhatEquiv n (1,i)) = k at hh h
  rcases k with ⟨b,a⟩
  change a = i at h
  subst a
  rw [matrixLeftBruhatEquiv_apply,matrixLeftBruhatEquiv_apply,map_one,one_mul] at hh
  have he := mul_right_cancel hh
  exact matrixGroupWeyl_wild_ne_borel n u b he.symm

theorem quadraticHecke_diagonal (i : MatrixCosetIndex n) :
    quadraticCoindCoordinates n
      (quadraticHeckeLinear n ((quadraticCoindCoordinates (E := E) n).symm (Pi.single i 1))) i = 0 := by
  change quadraticHeckeFun n ((quadraticCoindCoordinates (E := E) n).symm (Pi.single i 1))
    (matrixLeftBruhatEquiv n (1,i)) = 0
  unfold quadraticHeckeFun
  apply Finset.sum_eq_zero
  intro u _
  change borelQuadraticLine n
    ((matrixLeftBruhatEquiv n).symm
      (matrixGroupWeyl n * matrixGroupWild n u * matrixLeftBruhatEquiv n (1,i))).1
    ((Pi.single i 1 : MatrixCosetIndex n → E) ((matrixLeftBruhatEquiv n).symm
      (matrixGroupWeyl n * matrixGroupWild n u * matrixLeftBruhatEquiv n (1,i))).2) = 0
  rw [Pi.single_eq_of_ne (quadraticHecke_off_diagonal n u i),map_zero]

theorem quadraticHecke_trace :
    LinearMap.trace E (QuadraticCoindV (E := E) n) (quadraticHeckeLinear n) = 0 := by
  have ht := LinearMap.trace_conj' (quadraticHeckeLinear (E := E) n)
    (quadraticCoindCoordinates (E := E) n)
  rw [← ht]
  rw [LinearMap.trace_eq_matrix_trace E (Pi.basisFun E (MatrixCosetIndex n))]
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro i _
  simp only [Matrix.diag_apply]
  rw [LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
  exact quadraticHecke_diagonal n i

end Ree
